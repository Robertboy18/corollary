"""Run the examples unchanged on host/fake/fake_board.py or simulated RTL by replacing ttboard.demoboard."""


class DemoBoard:
    """`DemoBoard.get()` returns the board that the test has put into `board`."""
    board = None        # the test bench puts its board here

    @classmethod
    def get(cls):
        """The board, as in the SDK of Tiny Tapeout."""
        return cls.board
