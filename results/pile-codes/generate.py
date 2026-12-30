"""Regenerate the untrusted four-pile data in lean/Book.lean."""
from pathlib import Path
import argparse
from puzzle import table

HERE = Path(__file__).resolve().parent


def rows():
    score = table(1,9,20,39)
    values = []
    for a in range(40):
        cells = [score(d,c,b,a) for b in range(21) for c in range(10) for d in range(2)]
        assert all(v < 16 for v in cells)
        values.append('0x' + ''.join(format(v,'x') for v in reversed(cells)))

    def bracket(lo,hi,indent):
        if hi == lo+1:
            return indent + values[lo]
        mid = (lo+hi)//2
        return (indent + 'if a<' + str(mid) + ' then\n' + bracket(lo,mid,indent+'  ') +
                '\n'+indent+'else\n'+ bracket(mid,hi,indent+'  '))
    return bracket(0,40,'  ')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    args = cli.parse_args()
    book = HERE/'lean'/'Book.lean'
    src = book.read_text(encoding='utf-8')
    head = 'def row (a : Nat) : Nat :=\n'
    tail = '\n\ndef label : List Nat → Nat'
    start, end = src.index(head)+len(head), src.index(tail)
    text = src[:start]+rows()+src[end:]
    if args.write:
        book.write_text(text,encoding='utf-8',newline='\n')
    elif src != text:
        raise ValueError('The stored digits do not match')
    print('Matched 40 x 21 x 10 x 2 labels.')


if __name__ == '__main__':
    main()
