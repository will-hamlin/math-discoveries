# Puzzle

[Post this image first.](puzzle.png)

Can you pick a winning bite of chocolate without seeing the bottom row?

The top row has 9 squares. The other two have 7, 8 or 9. No row sticks out past the one above it.

Choose your row now. Then I’ll tell you the middle length. You have to name the square before I reveal the bottom length.

Bite a square and take everything to its right. Make the same cut in each row below. Whoever takes the red corner loses. After the first bite everyone sees the board.

# Answer

[Reveal image](answer.png)

Choose the bottom row. If the middle length is 7, 8 or 9, bite square 3, 1 or 7 respectively, counting from the left. The opponent gets a losing board every time.

There’s a rule for every width. Start with the winning bite on the full rectangle. Look at how many squares it leaves along the bottom. As long as both shorter rows are longer than that, the same row still has a winning bite.

We proved a uniform guarantee too. Even on a bar a million squares across, each shorter row can be missing up to 602 squares and you can still pick the row before seeing either length.

[The proof, Lean verification and credit to the earlier Chomp results](https://github.com/will-hamlin/math-discoveries/tree/main/results/hidden-rows)
