method Min(s : seq <int>) returns (m : int)
  requires |s| > 0
  ensures forall i :: 0 <= i < |s| ==> m <= s[i]
  ensures m in s[..]
{
  var n := 0;
  m := s[0];
  while n < |s|
	invariant 0 <= n <= |s|
	invariant m in s[..] // look at aliasing?
    invariant forall i :: (0 <= i < n ==> m <= s[i])
  {
    if m > s[n] {
	  m := s[n];
	}

    n := n + 1;
  }
  assert(n == |s|);
}

function Sum(s : seq<int>) : int {
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

method ComputeSum(s : seq<int>) returns (sum : int)
  ensures sum == Sum(s)
{
  sum := 0;
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
	invariant Sum(s) == sum + Sum(s[i..])
  {
    sum := sum + s[i];
    i := i + 1;
  }
}

method BoolSort(a : array<bool>) modifies a
  ensures forall i, j :: 0 <= i < j < a.Length ==> !a[i] || a[j]
{
  var lo, hi := 0, a.Length;
  while lo + 2 <= hi
    invariant 0 <= lo <= hi <= a.Length
	invariant forall i :: 0 <= i < lo ==> !a[i]
	invariant forall i :: hi <= i < a.Length ==> a[i]
	decreases hi - lo, lo < a.Length && a[lo]
  {
    if !a[lo] {
	  lo := lo + 1;
	} else if a[hi - 1] {
	  hi := hi - 1;
	} else {
	  a[lo], a[hi - 1] := a[hi - 1], a[lo];
	}
  }
}

type Name = string
datatype Expr = 
 | Lit(value : int)
 | Var(name : Name)
 | Plus(0 : Expr, 1: Expr)

type Env = map<Name, int>
function Eval(expr : Expr, env: Env): int
{
  match expr
  case Lit(x) => x
  case Var(n) => if n in env then env[n] else 0
  case Plus(left, right) => Eval(left, env) + Eval(right, env)
}

function FreeVars(expr: Expr): set<Name> {
  match expr
  case Lit(_) => {}
  case Var(n) => {n}
  case Plus(left, right) => FreeVars(left) + FreeVars(right)
}
