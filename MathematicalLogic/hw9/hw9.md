1. Zero is less than any number. 0 比任何数都要小。
   $$
   \forall x , \ N \ x \to lt \ zero \ x
   $$

2. If any number is interesting, than zero is interesting. 如果存在一个数是有趣的，那么零也是有趣的
   $$
   (\exists x, N \ x \land I \ x) \to I \ zero
   $$

   $$
   (\lnot \forall x, \lnot (N\ x \and I \  x) \to I zero)
   $$

3. No number is less than zero. 没有数字比零小。
   $$
   \lnot \exists x, N \ x  \and lt \ x \ zero \\
   \forall x, \lnot (N \ x \land lt \ x \ zero)\\
   \forall x, N\ x \to \lnot lt \ x \ zero
   $$

4. Any uninteresting number with the property that all smaller numbers are interesting certainly is interesting. 任何无趣的数，如果所有比它小的数字都是有趣的，那么它也是有趣的。
   $$
   \forall x, (N \ x \land \forall y, (N y \land lt \ y \ x) \to I \ y) \to I \ x
   $$

5. There is no number such that all numbers are less than it. 这里不存在一个数字，所有数字都比它小。
   $$
   \lnot \exists x, N \ x \land (\forall y, N y \to lt \ y \ x) \\
   \forall x, \lnot N \ x \or \lnot (\forall y, N \ y \to lt \ y \ x)
   $$

6. There is no number such that no number is less than it. 这里不存在一个数字，没有数字比他小
   $$
   \lnot \exists x, N \ x \and (\forall y, N \ y \to \lnot lt \ y \ x)\\
   \forall x, \lnot (N \ x \and (\forall y, N \ y \to \lnot lt \ y \ x))
   $$



**题目3：**

1. 存在一些人，他们在任何时间都可能被愚弄
   $$
   \exists x, P \ x \and (\forall t, T \ t \to F \ x \ t) \\
   \lnot \forall x, \lnot P \ x \or \lnot (\forall t, T \ t \to F \ x \ t)
   $$

2. 对每个人，都存在某个时间他在那时被愚弄
   $$
   \forall x, P \ x \to (\exists t, T \ t \and F \ x \ t)
   $$

3. 存在某个时间，所有人在那时都被愚弄
   $$
   \exists t, T \ t \and (\forall x, P \ x \to F \ x \ t) \\
   \lnot \forall t, \lnot (T \ t \and (\forall x, P \ x \to F \ x \ t))
   $$

4. 不可能在所有时间糊弄所有人
   $$
   \lnot (\forall t, T \ t \to (\forall x, P \ x \to F \ x \ t))
   $$
   