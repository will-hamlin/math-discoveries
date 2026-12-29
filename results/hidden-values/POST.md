# One letter changes the winner

## First post · attach puzzle.png

There are 1,024 ways to start this game. Exactly one wins.

Take the coin alone, or take any set of face-up cards, at least one. Each letter you take turns up its own blank bonus card at the end of your turn, once per letter.

Last move wins. What would you take?

## Reply · attach answer.png

Take the blank and A together. Leave the coin.

Now add one letter to a different card. Change FG to FGH.

Same ten cards. Same coin. Same nine bonuses.

All 1,024 moves lose.

## The trick · attach proof.png

On scratch paper, find a card with one letter left. Cross that letter off every card. Repeat.

The first deck erases all nine letters. The second stalls after six, leaving GH, GH and HI.

With one free card and one coin, an odd number of erasures wins. Even loses.

## Follow-up · attach edits.png

I tried all 64 ways to add a missing letter to a labeled card.

20 flip the winner. The other 44 keep the same winning move.

The seven green squares surprised me. Add any new letter to AB and it now takes four coins to balance this game. It used to take two.

## A separate post · attach jump.png

Take ten letters. Make one card for every nonempty combination. Add ten hidden bonuses, one for each letter.

With three blank cards, the game balances nine coins.

Add one more blank and it balances 1,037 coins.

A pile balances the cards when whoever moves first loses. You can take cards or reduce the pile by any positive amount on a turn.

## Credit

Card version of a position in [LinkStones by Oginuma and Shinoda](https://arxiv.org/pdf/2612.31793v1#page=12), with a separate coin pile. Will Hamlin with OpenAI Codex. The complete-erasure rule uses the [Jenkyns–Mayberry formula](https://math.colgate.edu/~integers/xg7/xg7.pdf#page=4) with card counts. Lean checks the two puzzle outcomes, the count of flips, the complete-erasure formula and the blank-card jump. The full values for every single-letter edit have a written proof and independent computations.

## Alt text

**Puzzle.** Ten face-up cards in two rows. Blank, A, AB, BC, CD, then DE, EF, FG, GH, HI. One coin sits beside them. Nine blank bonuses, one per letter, begin hidden. Take the coin alone or at least one face-up card. Reveal bonuses for letters taken at the end of each turn. Each bonus appears only once. Last move wins.

**Answer.** The blank and A are highlighted. All nine letters cross out on the first deck. Changing FG to FGH leaves G, H and I uncrossed, with no winning move.

**Proof.** A free card reveals no new bonus. Without the coin, take all free cards to leave none. With the coin, leave one free card and an even erasure count. To reduce the count by one, take every free card and every card revealing just the same single bonus.

**Edits.** Rows are the nine labeled cards. Columns are letters A to I. A dash marks a letter already present. The cards A, BC, DE and FG turn a win into a loss if given a letter later than their last. All seven additions to AB balance four coins. Every remaining addition balances two.

**Jump.** With one labeled card for each nonempty subset of ten letters and ten hidden bonuses, three blank cards balance nine coins. Four blanks balance all 1,037 cards. The sum 1 + 2 + 3 + 4 first reaches ten.
