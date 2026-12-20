import TimeTravelZF.CertificateDenialTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.DenialCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)


def atomStepFor (p : P) :=
  let pair := paired (p.apply₂ Target.l W) (p.apply₂ Target.r W)
  choose 0 (tagged 6 pair) (tagged 7 pair)
def atomP := scan (atomStepFor termP)
def A (x d : Nat) := atKey (atomStepFor termP) x d
def formStepFor (u : P) :=
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (u.apply₂ Target.raw W) (choose 1 (tagged 8 (fetch Target.raw W))
    (choose 2 (tagged 9 pair) (tagged 11 (fetch Target.raw (succ.apply₁ W)))))
def formP := scan (formStepFor atomP)
def F (x d : Nat) := atKey (formStepFor atomP) x d

theorem atomNodeFor (p : P) (i x y d : Nat) :
    atKey (atomStepFor p) (node i (Coding.pair x y)) d =
      tagCode (if i = 0 then 6 else 7) (pairCodeOf (p.eval (two x d)) (p.eval (two y d))) := by
  rw [evalScan]
  change (choose 0 _ _).eval (Indexed.env (atomStepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,Target.leftAt,Target.rightAt,Indexed.width]
  split <;> rfl

theorem atomNode (i x y d : Nat) :
    A (node i (Coding.pair x y)) d =
      tagCode (if i = 0 then 6 else 7) (pairCodeOf (T x d) (T y d)) := atomNodeFor termP i x y d

theorem atomEq (m d : Nat) (a : Signed.Atom) (h : a.arity ≤ m+d) :
    A a.code d = term (Specialize.formula (Reflection.variables m) d
      (Aux.ArithTransfer.numericAtom Signed.Term.var a)) := by
  cases a with
  | eq x y =>
    rw [Signed.Atom.arity] at h
    simp only [Signed.Atom.code,atomNode,↓reduceIte,
      termEq m d x (Nat.le_trans (Nat.le_max_left _ _) h),
      termEq m d y (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 6 _ _
  | lt x y =>
    rw [Signed.Atom.arity] at h
    simp only [Signed.Atom.code,atomNode,reduceCtorEq,↓reduceIte,
      termEq m d x (Nat.le_trans (Nat.le_max_left _ _) h),
      termEq m d y (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 7 _ _

theorem formNodeFor (p : P) (j x d : Nat) : atKey (formStepFor p) (node j x) d =
    if j = 0 then p.eval (two x d) else if j = 1 then tagCode 8 (atKey (formStepFor p) x d)
    else if j = 2 then tagCode 9 (pairCodeOf (atKey (formStepFor p) (unpair x).1 d) (atKey (formStepFor p) (unpair x).2 d))
    else tagCode 11 (atKey (formStepFor p) x (d+1)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have binder : (fetch Target.raw (succ.apply₁ W)).eval
      (Indexed.env (formStepFor p) (node j (Coding.pair a b)) d) = atKey (formStepFor p) (Coding.pair a b) (d+1) :=
    Indexed.lookup (Target.rawAt _ _ _ _) ((Symbol.succEval _ _).trans (congrArg Nat.succ (Indexed.width _ _ _)))
      (Indexed.deeper _ (right_lt_node _ _))
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ _))).eval (Indexed.env (formStepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,Target.rawAt,Indexed.width,previous,
    previousL,previousR,binder,unpair_pair]

theorem formNode (j x d : Nat) : F (node j x) d =
    if j = 0 then A x d else if j = 1 then tagCode 8 (F x d)
    else if j = 2 then tagCode 9 (pairCodeOf (F (unpair x).1 d) (F (unpair x).2 d))
    else tagCode 11 (F x (d+1)) := formNodeFor atomP j x d

theorem formEq (m d : Nat) (B : Signed.Formula) (h : B.arity ≤ m+d) :
    F B.code d = term (Specialize.formula (Reflection.variables m) d
      (Aux.ArithTransfer.numeric Signed.Term.var B)) := by
  induction B generalizing d with
  | atom a => simp only [Signed.Formula.code,formNode,↓reduceIte]; exact atomEq m d a h
  | neg a ih =>
    simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,ih d h]
    exact tagEq 8 _
  | conj a b l r =>
    rw [Signed.Formula.arity] at h
    simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,unpair_pair,
      l d (Nat.le_trans (Nat.le_max_left _ _) h),r d (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 9 _ _
  | ex a ih =>
    rw [Signed.Formula.arity] at h
    simp only [Signed.Formula.code,formNode,reduceCtorEq,↓reduceIte,ih (d+1) (by omega),
      Aux.ArithTransfer.numeric,Transfer.Matrix.underVar]
    exact tagEq 11 _

def denial := tagged 8 (formP.apply₂ (.proj 1) (.zero 2))
def code : Term 2 := .binary denial (.var 0) (.var 1)

theorem exactCode (m : Nat) (B : Signed.Formula) (h : B.arity ≤ m) :
    Pattern.eval (two m B.code) code = term (Specialize.denial B (Reflection.variables m)) := by
  rw [code,Layout.generic,denial,taggedEq,app₂,project,last₂,Symbol.zeroEval]
  change tagCode 8 (F B.code 0) = _
  rw [formEq m 0 B h]
  exact tagEq 8 _

end TimeTravelZF.Arithmetic.Certificate.DenialCode