# Examples for the Tiny Tapeout demo board

Pick one of these MicroPython examples to send a line, scan a bus or check a CRC. They run on the demo board’s microcontroller using `ttboard` and `host/corollary_host.py`.

| script | what it does | needs |
|---|---|---|
| `uart_hello.py` | sends a line with `uart_tx` and receives it with `uart_rx` on the same pad | nothing; a serial adapter on the TX pin to watch |
| `i2c_scan.py` | scans the I2C bus and lists the addresses that acknowledge | an I2C device with pull-ups on SDA and SCL |
| `load_firmware.py` | loads an image by name from the board's file system, reads it back, and runs `crc_stream`, the program for checksums, against a CRC-32 computed on the host | nothing |

Copy the driver, the firmware images and a script to the board, then run it:

```
mpremote mkdir :firmware
mpremote cp firmware/*.json :firmware/
mpremote cp host/corollary_host.py :
mpremote cp examples/uart_hello.py :
mpremote exec "import uart_hello; uart_hello.main()"
```

Each script selects the design, starts the 25 MHz clock, resets the chip and checks that it answers with its ID before
loading anything. The pins are the ones that the firmware images name, and each script prints them.

These scripts haven't run on a board yet. They run unchanged on the Verilog in simulation (`host/test_host_rtl.py`) and
under the MicroPython Unix port against a stand-in board (`host/smoke.py`).
