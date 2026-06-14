-- ============================================================
-- EdgeTX CRSF Ground Station Bridge Script v1.1
-- For: HelloRadio V16 (and other EdgeTX radios)
--
-- SD card path: /SCRIPTS/TELEMETRY/crsf_gs.lua
-- Run from: Telemetry screen -> Long press -> Execute Script
--
-- IMPORTANT SETUP (do this BEFORE running script):
--   1. EdgeTX System Settings -> USB Mode -> Serial
--   2. EdgeTX System Settings -> Special Functions ->
--      Assign "Serial Port" to a Lua telemetry script,
--      OR set the debug/USB port to be used by Lua
--   3. Connect USB cable to PC
-- ============================================================

local VERSION = "v1.1"
local BAUDRATE = 115200

-- CRSF Protocol Constants
local CRSF_ADDR_MODULE = 0xEE
local CRSF_UART_SYNC = 0xC8
local CRSF_TYPE_CHANNELS = 0x16
local CRSF_CH_CENTER = 992
local CRSF_CH_MAX = 2047

-- CRC8 lookup table (polynomial 0xD5)
local crc8tab = {
  0x00,0xD5,0x7F,0xAA,0xFE,0x2B,0x81,0x54,
  0x29,0xFC,0x56,0x83,0xD7,0x02,0xA8,0x7D,
  0x52,0x87,0x2D,0xF8,0xAC,0x79,0xD3,0x06,
  0x7B,0xAE,0x04,0xD1,0x85,0x50,0xFA,0x2F,
  0xA4,0x71,0xDB,0x0E,0x5A,0x8F,0x25,0xF0,
  0x8D,0x58,0xF2,0x27,0x73,0xA6,0x0C,0xD9,
  0xF6,0x23,0x89,0x5C,0x08,0xDD,0x77,0xA2,
  0xDF,0x0A,0xA0,0x75,0x21,0xF4,0x5E,0x8B,
  0x9D,0x48,0xE2,0x37,0x63,0xB6,0x1C,0xC9,
  0xB4,0x61,0xCB,0x1E,0x4A,0x9F,0x35,0xE0,
  0xCF,0x1A,0xB0,0x65,0x31,0xE4,0x4E,0x9B,
  0xE6,0x33,0x99,0x4C,0x18,0xCD,0x67,0xB2,
  0x39,0xEC,0x46,0x93,0xC7,0x12,0xB8,0x6D,
  0x10,0xC5,0x6F,0xBA,0xEE,0x3B,0x91,0x44,
  0x6B,0xBE,0x14,0xC1,0x95,0x40,0xEA,0x3F,
  0x42,0x97,0x3D,0xE8,0xBC,0x69,0xC3,0x16,
  0xE3,0x36,0x9C,0x49,0x1D,0xC8,0x62,0xB7,
  0xCA,0x1F,0xB5,0x60,0x34,0xE1,0x4B,0x9E,
  0xB1,0x64,0xCE,0x1B,0x4F,0x9A,0x30,0xE5,
  0x98,0x4D,0xE7,0x32,0x66,0xB3,0x19,0xCC,
  0x47,0x92,0x38,0xED,0xB9,0x6C,0xC6,0x13,
  0x6E,0xBB,0x11,0xC4,0x90,0x45,0xEF,0x3A,
  0x15,0xC0,0x6A,0xBF,0xEB,0x3E,0x94,0x41,
  0x3C,0xE9,0x43,0x96,0xC2,0x17,0xBD,0x68,
  0x7A,0xAF,0x05,0xD0,0x84,0x51,0xFB,0x2E,
  0x53,0x86,0x2C,0xF9,0xAD,0x78,0xD2,0x07,
  0x28,0xFD,0x57,0x82,0xD6,0x03,0xA9,0x7C,
  0x01,0xD4,0x7E,0xAB,0xFF,0x2A,0x80,0x55,
}

-- State variables
local connected = false
local crsfRxEnabled = false     -- trainer crsf on/off: receive from GS
local streamEnabled = false     -- stream on/off: send channels to GS
local rxLineBuf = ""            -- Text line buffer for CLI input
local crsfState = 0             -- CRSF parser state: 0=sync, 1=len, 2=data
local crsfRxBuf = {}            -- Receive buffer (table of bytes)
local crsfRxIdx = 0
local crsfRxLen = 0
local lastStreamTime = 0
local STREAM_INTERVAL_10MS = 5  -- 20Hz = every 50ms = 5 * 10ms units

-- Trainer received channels (from ground station), range -1024..1024
local trainerCh = {}
for i = 1, 16 do trainerCh[i] = 0 end

-- Channel source mapping for getValue()
-- CH1=Ail, CH2=Ele, CH3=Thr, CH4=Rud, CH5-16
local chSources = { "ail", "ele", "thr", "rud" }
for i = 5, 16 do chSources[i] = "ch" .. i end

-- ============================================================
-- Utility Functions
-- ============================================================

function crc8(data, len)
  local crc = 0
  for i = 1, len do
    local idx = bit.bxor(crc, data[i]) + 1
    if idx >= 1 and idx <= #crc8tab then
      crc = crc8tab[idx]
    else
      crc = 0
    end
  end
  return crc
end

function sendText(text)
  if not connected then return end
  serialWrite(text .. "\r\n")
end

-- Convert EdgeTX value (-1024..1024) to CRSF raw (0..2047)
function etxToCrsf(val)
  val = math.max(-1024, math.min(1024, val))
  return math.floor(((val + 1024) / 2048) * 2047)
end

-- Convert CRSF raw (0..2047) to EdgeTX value (-1024..1024)
function crsfToEtx(raw)
  raw = math.max(0, math.min(2047, raw))
  return math.floor((raw / 2047) * 2048) - 1024
end

-- ============================================================
-- CRSF Channel Frame Encode/Decode
-- ============================================================

-- Encode 16 channels into CRSF type 0x16 frame
-- Returns string of 26 bytes
function encodeCrsfChannels(chValues)
  local frame = {}
  frame[1] = CRSF_ADDR_MODULE    -- 0xEE
  frame[2] = 24                  -- payload length
  frame[3] = CRSF_TYPE_CHANNELS  -- 0x16

  -- Pack 16 x 11-bit channels into 22 bytes (bits 4..25)
  local bits = 0
  local bitsAvail = 0
  local idx = 4

  for i = 1, 16 do
    local val = bit.band(etxToCrsf(chValues[i]), 0x7FF)
    bits = bit.bor(bits, bit.lshift(val, bitsAvail))
    bitsAvail = bitsAvail + 11
    while bitsAvail >= 8 do
      frame[idx] = bit.band(bits, 0xFF)
      bits = bit.rshift(bits, 8)
      bitsAvail = bitsAvail - 8
      idx = idx + 1
    end
  end

  -- Pad remaining bits if any
  if bitsAvail > 0 then
    frame[idx] = bit.band(bits, 0xFF)
  end

  -- CRC over type + payload (bytes 3..25)
  local crcData = {}
  for i = 3, 25 do crcData[i-2] = frame[i] end
  frame[26] = crc8(crcData, 23)

  -- Convert table to binary string
  local s = ""
  for i = 1, 26 do
    s = s .. string.char(frame[i])
  end
  return s
end

-- Decode CRSF type 0x16 frame into 16 channel values (0..2047 each)
function decodeCrsfChannels(frame)
  if #frame < 26 then return nil end
  if frame[1] ~= CRSF_ADDR_MODULE and frame[1] ~= CRSF_UART_SYNC then return nil end
  if frame[2] ~= 24 then return nil end
  if frame[3] ~= CRSF_TYPE_CHANNELS then return nil end

  -- Verify CRC
  local crcData = {}
  for i = 3, 25 do crcData[i-2] = frame[i] end
  if crc8(crcData, 23) ~= frame[26] then return nil end

  -- Unpack 22 bytes into 16 x 11-bit channels
  local data = {}
  for i = 1, 22 do data[i] = frame[i+2] end

  local channels = {}
  local bits = 0
  local bitsAvail = 0
  local byteIdx = 1

  for i = 1, 16 do
    while bitsAvail < 11 do
      if byteIdx <= 22 then
        bits = bit.bor(bits, bit.lshift(data[byteIdx], bitsAvail))
        byteIdx = byteIdx + 1
      else
        break
      end
      bitsAvail = bitsAvail + 8
    end
    channels[i] = bit.band(bits, 0x7FF)
    bits = bit.rshift(bits, 11)
    bitsAvail = bitsAvail - 11
  end

  return channels
end

-- ============================================================
-- CRSF Frame Parser (byte-by-byte state machine)
-- ============================================================

function processByte(byte)
  if crsfState == 0 then
    -- Looking for sync byte
    if byte == CRSF_ADDR_MODULE or byte == CRSF_UART_SYNC then
      crsfRxBuf = {}
      crsfRxBuf[1] = byte
      crsfRxIdx = 2
      crsfState = 1
    else
      return false  -- Not sync, caller should try text processing
    end
  elseif crsfState == 1 then
    -- Expecting length byte
    if byte >= 2 and byte <= 30 then
      crsfRxBuf[2] = byte
      crsfRxLen = byte
      crsfRxIdx = 3
      crsfState = 2
    else
      crsfState = 0
      return false
    end
  elseif crsfState == 2 then
    -- Collecting data bytes
    crsfRxBuf[crsfRxIdx] = byte
    crsfRxIdx = crsfRxIdx + 1
    if crsfRxIdx >= crsfRxLen + 2 then
      -- Frame complete!
      crsfState = 0
      if crsfRxBuf[3] == CRSF_TYPE_CHANNELS then
        local ch = decodeCrsfChannels(crsfRxBuf)
        if ch then
          for i = 1, 16 do
            trainerCh[i] = crsfToEtx(ch[i])
          end
        end
      end
    end
  end
  return true  -- Byte consumed by CRSF parser
end

-- ============================================================
-- CLI Command Handler
-- ============================================================

function handleCommand(cmd)
  cmd = string.lower(cmd)
  cmd = string.match(cmd, "^%s*(.-)%s*$") or ""

  if cmd == "help" then
    sendText("=== CRSF Ground Station Bridge " .. VERSION .. " ===")
    sendText("Commands:")
    sendText("  trainer crsf on    - Enable CRSF input from GS")
    sendText("  trainer crsf off   - Disable CRSF input")
    sendText("  trainer stream on  - Stream channels TO GS")
    sendText("  trainer stream off - Stop streaming")
    sendText("  trainer status     - Show status")
    sendText("  print outputs      - Show channel values")
    sendText("  help               - This message")

  elseif cmd == "trainer crsf on" then
    crsfRxEnabled = true
    sendText("CRSF Rx: ON")

  elseif cmd == "trainer crsf off" then
    crsfRxEnabled = false
    for i = 1, 16 do trainerCh[i] = 0 end
    sendText("CRSF Rx: OFF")

  elseif cmd == "trainer stream on" then
    streamEnabled = true
    sendText("Stream: ON (20Hz)")

  elseif cmd == "trainer stream off" then
    streamEnabled = false
    sendText("Stream: OFF")

  elseif cmd == "trainer status" then
    sendText("--- Status ---")
    sendText("CRSF Rx: " .. (crsfRxEnabled and "ON" or "OFF"))
    sendText("Stream: " .. (streamEnabled and "ON" or "OFF"))
    sendText("Trainer Ch1-4: "
      .. trainerCh[1] .. " " .. trainerCh[2] .. " "
      .. trainerCh[3] .. " " .. trainerCh[4])

  elseif cmd == "print outputs" then
    local line = "Outputs: "
    for i = 1, 16 do
      local val = getValue(chSources[i]) or 0
      line = line .. "CH" .. i .. "=" .. val
      if i < 16 then line = line .. " | " end
    end
    sendText(line)

  else
    if cmd ~= "" then
      sendText("Unknown: " .. cmd)
      sendText("Type 'help'")
    end
  end
end

-- Process incoming text byte (build lines, execute commands)
function processTextByte(byte)
  if byte == 13 or byte == 10 then  -- CR or LF
    if rxLineBuf ~= "" then
      handleCommand(rxLineBuf)
      rxLineBuf = ""
    end
  elseif byte == 8 then  -- Backspace
    rxLineBuf = string.sub(rxLineBuf, 1, -2)
  elseif byte >= 32 and byte < 127 then
    rxLineBuf = rxLineBuf .. string.char(byte)
    if #rxLineBuf > 80 then
      rxLineBuf = string.sub(rxLineBuf, -80)
    end
  end
end

-- Process all incoming serial data (mix of CRSF binary + CLI text)
function processData(data)
  if not data or #data == 0 then return end

  for i = 1, #data do
    local b = string.byte(data, i)

    if crsfState == 0 then
      -- Not inside a CRSF frame: try parser first
      local consumed = processByte(b)
      if not consumed then
        -- Not a CRSF sync byte, treat as text/CLI
        processTextByte(b)
      end
    else
      -- Inside a CRSF frame: keep feeding parser
      processByte(b)
    end
  end
end

-- ============================================================
-- Main Script Entry Points
-- ============================================================

local function init()
  -- Set baudrate for the serial port assigned to this Lua script
  setSerialBaudrate(BAUDRATE)
  connected = true

  -- Send welcome banner
  sendText("")
  sendText("=== CRSF Ground Station Bridge " .. VERSION .. " ===")
  sendText("HelloRadio V16 Ready")
  sendText("Baud: " .. BAUDRATE)
  sendText("Type 'help' for commands")
  sendText("")
end

local function run(event)
  -- Handle exit key
  if event == EVT_EXIT_BREAK then
    return 1
  end

  -- Read incoming data from serial port
  -- Use serialRead(0) to read ALL available bytes (non-blocking)
  local data = serialRead(0)
  if data and #data > 0 then
    processData(data)
  end

  -- Send channel data to ground station at 20Hz when streaming enabled
  if streamEnabled then
    local now = getTime()  -- returns time in 10ms units
    if now - lastStreamTime >= STREAM_INTERVAL_10MS then
      lastStreamTime = now
      local chVals = {}
      for i = 1, 16 do
        chVals[i] = getValue(chSources[i]) or 0
      end
      local frame = encodeCrsfChannels(chVals)
      serialWrite(frame)
    end
  end

  -- ===== LCD Display =====
  lcd.clear()

  -- Header
  lcd.drawText(1, 0, "CRSF GS Bridge " .. VERSION, INVERS + SMLSIZE)

  -- Status line
  lcd.drawText(1, 12, "Rx:" .. (crsfRxEnabled and "ON " or "OFF")
    .. "  Tx:" .. (streamEnabled and "ON " or "OFF"), SMLSIZE)

  -- Trainer channel values (if receiving from GS)
  if crsfRxEnabled then
    lcd.drawText(1, 24, "Trainer Ch:", SMLSIZE)
    local line = ""
    for i = 1, 8 do
      line = line .. string.format("%4d", trainerCh[i])
    end
    lcd.drawText(1, 36, line, SMLSIZE + 0)
    local line2 = ""
    for i = 9, 16 do
      line2 = line2 .. string.format("%4d", trainerCh[i])
    end
    lcd.drawText(1, 48, line2, SMLSIZE)
  else
    lcd.drawText(1, 24, "Waiting for CRSF data...", SMLSIZE)
  end

  -- Instructions
  lcd.drawText(1, LCD_H - 12, "[EXIT] Quit  [ENTER] Help", SMLSIZE + BLINK)

  return 0
end

return { run = run, init = init }
