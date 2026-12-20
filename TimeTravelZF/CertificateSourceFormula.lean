import TimeTravelZF.CertificateSourceTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

def atomStepFor (termP : P) :=
  let pair := paired (termP.apply₂ Target.l W) (termP.apply₂ Target.r W)
  choose 0 (tagged 6 pair) (tagged 7 pair)
def atomStep := atomStepFor termP
def atomP := scan atomStep
def A (x : Nat) := atKey atomStep x 0
def formStepFor (atomP : P) :=
  let pair := paired (fetch Target.l W) (fetch Target.r W)
  choose 0 (atomP.apply₂ Target.raw W) (choose 1 (tagged 8 (fetch Target.raw W))
    (choose 2 (tagged 9 pair) (tagged 11 (fetch Target.raw W))))
def formStep := formStepFor atomP
def formP := scan formStep
def F (x : Nat) := atKey formStep x 0

theorem atomNodeFor (p : P) (i x y : Nat) :
    atKey (atomStepFor p) (node i (Coding.pair x y)) 0 =
      tagCode (if i = 0 then 6 else 7) (pairCodeOf (p.eval (two x 0)) (p.eval (two y 0))) := by
  rw [evalScan]
  change (choose 0 _ _).eval (Indexed.env (atomStepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,Target.leftAt,Target.rightAt,Indexed.width]
  split <;> rfl

theorem atomNode (i x y : Nat) :
    A (node i (Coding.pair x y)) =
      tagCode (if i = 0 then 6 else 7) (pairCodeOf (T x) (T y)) := atomNodeFor termP i x y

theorem atomEq (a : Signed.Atom) :
    A a.code = program (Source.Quote.form (Aux.ArithTransfer.numericAtom Signed.Term.var a)) := by
  cases a with
  | eq x y | lt x y => rw [Signed.Atom.code,atomNode,termEq,termEq,mkEq]; exact tagEq _ _

theorem formNodeFor (p : P) (j x : Nat) : atKey (formStepFor p) (node j x) 0 =
    if j = 0 then p.eval (two x 0) else if j = 1 then tagCode 8 (atKey (formStepFor p) x 0)
    else if j = 2 then tagCode 9 (pairCodeOf (atKey (formStepFor p) (unpair x).1 0) (atKey (formStepFor p) (unpair x).2 0))
    else tagCode 11 (atKey (formStepFor p) x 0) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ _))).eval (Indexed.env (formStepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,Target.rawAt,Indexed.width,previous,
    previousL,previousR,unpair_pair]

theorem formNode (j x : Nat) : F (node j x) =
    if j = 0 then A x else if j = 1 then tagCode 8 (F x)
    else if j = 2 then tagCode 9 (pairCodeOf (F (unpair x).1) (F (unpair x).2))
    else tagCode 11 (F x) := formNodeFor atomP j x

def symbol (B : Signed.Formula) :=
  Source.Quote.form (Aux.ArithTransfer.numeric Signed.Term.var B)

theorem formEq (B : Signed.Formula) : F B.code = program (symbol B) := by
  unfold symbol
  induction B with
  | atom a => rw [Signed.Formula.code,formNode]; exact atomEq a
  | neg a ih => rw [Signed.Formula.code,formNode,ih]; exact tagEq 8 _
  | conj a b l r => rw [Signed.Formula.code,formNode,unpair_pair,l,r,mkEq]; exact tagEq 9 _
  | ex a ih => rw [Signed.Formula.code,formNode,ih,Aux.ArithTransfer.numeric,
      Transfer.Matrix.underVar]; exact tagEq 11 _

end TimeTravelZF.Arithmetic.Certificate.SourceProgram