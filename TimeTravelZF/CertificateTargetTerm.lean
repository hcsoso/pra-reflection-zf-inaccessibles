import TimeTravelZF.CertificateChecked

/-! Translation of signed arithmetic expressions to numerical PRA terms.
The proof variable is inserted after exactly the d surrounding binders. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Target
open Program Stopping Coding Indexed PRLogic Scan.MP

abbrev P := Program 2
def c (n : Nat) := constNat 2 n
def raw := rhs X
def tag := lhs X
def v (d i : Nat) := node 0 (if i < d then i else i+1)
def l := leftCode.apply₁ raw
def r := rightCode.apply₁ raw
def pair (x y : P) := nodeCode.apply₂ x y
def wrapP (k : Nat) (x : P) := pair (c k) x
def unary (f : Nat) (x : P) := wrapP 1 (wrapP 1 (wrapP f (pair x (c 0))))
def binary (f : Nat) (x y : P) := wrapP 1 (wrapP 2 (wrapP f (pair x (pair y (c 0)))))
def choose (j : Nat) (a b : P) := Symbol.branch j a b
def termStep :=
  choose 0 Shift.variableP (choose 1 (c Base.Equations.literal)
    (choose 2 (unary (program .succ) (fetch raw W))
      (choose 3 (binary (program .add) (fetch l W) (fetch r W))
        (binary (program .mul) (fetch l W) (fetch r W)))))
def termP := scan termStep
def T (x d : Nat) := atKey termStep x d

theorem leftSmall (i a b : Nat) : a < node i (Coding.pair a b) :=
  Nat.lt_of_le_of_lt (left_le_pair _ _) (right_lt_node _ _)
theorem rightSmall (i a b : Nat) : b < node i (Coding.pair a b) :=
  Nat.lt_of_le_of_lt (right_le_pair _ _) (right_lt_node _ _)
theorem rawAt (s : P) (i x d : Nat) : raw.eval (env s (node i x) d) = x := by
  rw [raw,rhsValue,source,sndNode]
theorem leftAt (s : P) (i x y d : Nat) :
    l.eval (env s (node i (Coding.pair x y)) d) = x := by
  rw [l,app₁,rawAt,eval_leftCode,unpair_pair]
theorem rightAt (s : P) (i x y d : Nat) :
    r.eval (env s (node i (Coding.pair x y)) d) = y := by
  rw [r,app₁,rawAt,eval_rightCode,unpair_pair]
theorem choice (s : P) (i x d j : Nat) (a b : P) :
    (choose j a b).eval (env s (node i x) d) =
      if i = j then a.eval (env s (node i x) d) else b.eval (env s (node i x) d) := by
  rw [choose,Symbol.branch,app₃,eval_ifZero,Symbol.flagEq,lhsValue,source,fstNode,eval_constNat]
  split <;> simp_all
theorem cEq (n : Nat) (ρ : Fin 2 → Nat) : (c n).eval ρ = n := eval_constNat _ _
theorem pairEq (a b : P) (ρ : Fin 2 → Nat) :
    (pair a b).eval ρ = node (a.eval ρ) (b.eval ρ) := eval_nodeCode _ _
theorem wrapEq (k : Nat) (a : P) (ρ : Fin 2 → Nat) :
    (wrapP k a).eval ρ = node k (a.eval ρ) := by rw [wrapP,pairEq,cEq]
theorem unaryEq (f : Nat) (x : P) (ρ : Fin 2 → Nat) :
    (unary f x).eval ρ = TI.unaryApp f (x.eval ρ) := by
  simp only [unary,wrapEq,pairEq,cEq,TI.unaryApp]
theorem binaryEq (f : Nat) (x y : P) (ρ : Fin 2 → Nat) :
    (binary f x y).eval ρ = TI.binaryApp f (x.eval ρ) (y.eval ρ) := by
  simp only [binary,wrapEq,pairEq,cEq,TI.binaryApp]

theorem previous (s : P) (i a d : Nat) :
    (fetch raw W).eval (env s (node i a) d) = atKey s a d :=
  lookup (rawAt _ _ _ _) (width _ _ _) (fixed d (right_lt_node _ _))
theorem previousL (s : P) (i a b d : Nat) :
    (fetch l W).eval (env s (node i (Coding.pair a b)) d) = atKey s a d :=
  lookup (leftAt _ _ _ _ _) (width _ _ _) (fixed d (leftSmall _ _ _))
theorem previousR (s : P) (i a b d : Nat) :
    (fetch r W).eval (env s (node i (Coding.pair a b)) d) = atKey s b d :=
  lookup (rightAt _ _ _ _ _) (width _ _ _) (fixed d (rightSmall _ _ _))

theorem termNode (i x d : Nat) :
    T (node i x) d =
      if i = 0 then v d x else if i = 1 then Base.Equations.literal
      else if i = 2 then TI.unaryApp (program .succ) (T x d)
      else TI.binaryApp (if i = 3 then program .add else program .mul)
        (T (unpair x).1 d) (T (unpair x).2 d) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have u : Shift.variableP.eval (env termStep (node i (Coding.pair a b)) d) =
      v d (Coding.pair a b) := by
    change (nodeCode.apply₂ (.zero 2) (ifLt raw W raw (succ.apply₁ raw))).eval _ = _
    rw [app₂,eval_nodeCode,eval_ifLt,Symbol.succEval,rawAt,width]
    rfl
  rw [T,evalScan]
  change (choose 0 Shift.variableP (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval
    (env termStep _ _) = _
  rw [choice,choice,choice,choice,u,cEq,unaryEq,binaryEq,binaryEq,
    previous,previousL,previousR,unpair_pair]
  by_cases e : i = 3 <;> simp only [e,↓reduceIte,T]

variable {n d : Nat} {xs : List (Term n)}
def Slots (xs : List (Term n)) (d : Nat) :=
  ∀ i, i < xs.length → term (xs.getD i .zero) = v d i

theorem termEq (ok : Slots xs d) (t : Signed.Term) (lt : t.arity ≤ xs.length) :
    T t.code d = term (NumberTerms.expr xs t) := by
  induction t with
  | var i => rw [Signed.Term.code,termNode]; exact (ok i lt).symm
  | zero => rw [Signed.Term.code,termNode]; rfl
  | succ t ih => rw [Signed.Term.code,termNode,ih lt]; rfl
  | add x y l r | mul x y l r =>
    rw [Signed.Term.arity] at lt
    rw [Signed.Term.code,termNode,unpair_pair,l (Nat.le_trans (Nat.le_max_left _ _) lt),
      r (Nat.le_trans (Nat.le_max_right _ _) lt)]
    rfl

end TimeTravelZF.Arithmetic.Certificate.Target