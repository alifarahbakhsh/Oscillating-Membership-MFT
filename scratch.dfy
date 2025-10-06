predicate p(x: nat, y: nat) {
  x == y
}

method m(x: nat, y: nat)
{
  assume x == y;
  assert p(x, y);
}