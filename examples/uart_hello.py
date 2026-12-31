"""Send a line over UART and read it back on the demo board.

Copy to the board (for example with mpremote):
    host/corollary_host.py         ->  /corollary_host.py
    firmware/uart_tx.json, uart_rx.json  ->  /firmware/
    examples/uart_hello.py         ->  /uart_hello.py
then, at the REPL:  import uart_hello; uart_hello.main()

Machine 0 runs uart_tx and machine 1 runs uart_rx, moved onto the transmit pad, so the text
comes back without any wiring. Put a USB serial adapter's RX on that uio pin (printed below)
to see it on a terminal at 115200 8N1.
"""

from ttboard.demoboard import DemoBoard
from corollary_host import Corollary

FIRMWARE = "firmware"       # directory of the firmware JSON files on the board
CLOCK_HZ = 25_000_000


def main(text="Hello from Corollary\n", baud=115200):
    tt = DemoBoard.get()
    tt.shuttle.tt_um_robertboy18_corollary.enable()
    tt.clock_project_PWM(CLOCK_HZ)
    tt.reset_project(True)
    tt.reset_project(False)

    corollary = Corollary(tt)
    if not corollary.alive():
        raise OSError("no answer from Corollary: is the design selected and clocked?")

    tx = Corollary.firmware(FIRMWARE + "/uart_tx.json")
    rx = Corollary.firmware(FIRMWARE + "/uart_rx.json")
    pad = tx["pins"]["tx"]
    rx = Corollary.retarget(rx, in_=pad, jmp=pad)   # listen on the transmit pad
    # Receiver first: its setup releases the pad, the transmitter's setup then drives it.
    corollary.load(1, rx, len(tx["words"]))         # the two programs share the 32 words
    corollary.load(0, tx)
    divider = CLOCK_HZ // (8 * baud)                # eight execution cycles per bit
    corollary.set_clkdiv(0, divider)
    corollary.set_clkdiv(1, divider)
    corollary.verify()                              # read programs and registers back
    corollary.enable(0b011)

    print("UART TX on uio[%d] at %d baud" % (pad, CLOCK_HZ // (8 * divider)))
    echo = ""
    for ch in text:
        corollary.putc(0, ord(ch))
        echo += chr(corollary.getc(1))              # one byte at a time: the FIFO holds four
    print("sent    ", repr(text))
    print("received", repr(echo))
    return echo


if __name__ == "__main__":
    main()
