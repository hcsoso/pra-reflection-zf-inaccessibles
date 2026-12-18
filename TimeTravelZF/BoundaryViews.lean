import TimeTravelZF.BoundarySaturation
import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumExtend
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

def liftDot : Program 2 :=
  let d : Program 2 := .proj 0
  let t := rightCode.apply₁ d
  let q := rightCode.apply₁ t
  let credit := Program.succ.apply₁ (leftCode.apply₁ q)
  let data := pairCode.apply₂ credit (rightCode.apply₁ q)
  pairCode.apply₂ (constNat 2 0) (pairCode.apply₂ (leftCode.apply₁ d)
    (pairCode.apply₂ (leftCode.apply₁ t) data))

def raised (d : Term n) := Travel.mapped liftDot d .zero

def liftEq (f t c h : Term n) :
    Proof Δ (.eq (.binary liftDot (Travel.dot f t c h) .zero)
      (pair .zero (Travel.dot f t (.unary .succ c) h))) := by
  let xs : Fin 2 → Term n := Fin.cases (Travel.dot f t c h) (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (Travel.dot f t c h)) := .equation (.proj 0 xs)
  have q := Target.right (Target.right e)
  have val := binaryComp .pairCode _ _ xs (unaryComp .succ _ xs (left q)) (Target.right q)
  exact binaryComp .pairCode _ _ xs (numeralEquation xs 0) (binaryComp .pairCode _ _ xs
    (left e) (binaryComp .pairCode _ _ xs (left (Target.right e)) val))

def sizeLaw (op : Program 2) : Travel.Law where
  claim g p _ := .eq (.unary Lists.size (Travel.mapped op g p)) (.unary Lists.size g)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Travel.mapped,Formula.subst,Term.subst_binary,Term.subst_unary]

def sizeRules (op : Program 2) : (sizeLaw op).Rules where
  nil p _ := mapOne Lists.size (Travel.mappedNil op p)
  cons x g p _ ih := (mapOne Lists.size (Travel.mappedCons op x g p)).eqTrans
    ((sizeCons _ _).eqTrans ((mapOne .succ ih).eqTrans (sizeCons _ _).symmEq))

def mappedSize (op : Program 2) (g p : Term n) :
    Proof Δ (.eq (.unary Lists.size (Travel.mapped op g p)) (.unary Lists.size g)) :=
  (sizeLaw op).prove (sizeRules op) g p .zero

open Travel.Agreement.ProofTree.Depth.Ledger.Minimum in
def mappedSave (op : Program 2) (g x : Term n) :
    Proof Δ (.eq (Travel.mapped op (savedPage g x) .zero)
      (savedPage (Travel.mapped op g .zero) (.binary op x .zero))) :=
  (mapTwo (Lists.transform op) (extendEq _ _).symmEq (.refl .zero)).eqTrans
    (((snocLaw op).prove (snocRules op) g x .zero).eqTrans (extendEq _ _))

def old : Program 2 :=
  pairCode.apply₂ ((Lists.transform liftDot).apply₂ (leftCode.apply₁ (.proj 0)) (constNat 2 0))
    (rightCode.apply₁ (.proj 0))

def new : Program 2 :=
  let b : Program 2 := .proj 0
  let r := rightCode.apply₁ b
  pairCode.apply₂ (leftCode.apply₁ b) (pairCode.apply₂ (leftCode.apply₁ r)
    (rightCode.apply₁ (rightCode.apply₁ r)))

def oldEq (d r : Term n) :
    Proof Δ (.eq (.binary old (pair d r) .zero) (pair (raised d) r)) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (pair d r)) := .equation (.proj 0 xs)
  exact binaryComp .pairCode _ _ xs
    (binaryComp (Lists.transform liftDot) _ _ xs (left e) (numeralEquation xs 0)) (Target.right e)

def newEq (d g m k : Term n) :
    Proof Δ (.eq (.binary new (Target.body d g m k) .zero) (pair d (pair g k))) := by
  let xs : Fin 2 → Term n := Fin.cases (Target.body d g m k) (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (Target.body d g m k)) := .equation (.proj 0 xs)
  exact binaryComp .pairCode _ _ xs (left e) (binaryComp .pairCode _ _ xs
    (left (Target.right e)) (Target.right (Target.right (Target.right e))))

def same (x y : Term n) := Formula.eq (.binary old x .zero) (.binary new y .zero)
def pages (p q : Term n) := Formula.eq (Travel.mapped old p .zero) (Travel.mapped new q .zero)

def sameOf (m k : Term n) (ds : Proof Δ (.eq (raised d) t)) (gs : Proof Δ (.eq g r)) :
    Proof Δ (same (pair d (pair g k)) (Target.body t r m k)) :=
  (oldEq _ _).eqTrans ((mapTwo .pairCode ds (mapTwo .pairCode gs (.refl _))).eqTrans
    (newEq _ _ _ _).symmEq)

def save (past : Proof Δ (pages p t)) (now : Proof Δ (same x y)) :
    Proof Δ (pages (savedPage p x) (savedPage t y)) :=
  (mappedSave old _ _).eqTrans ((mapTwo Lists.append past (mapTwo .nodeCode now (.refl _))).eqTrans
    (mappedSave new _ _).symmEq)

def pageLength (past : Proof Δ (pages p t)) :
    Proof Δ (.eq (.unary Lists.size p) (.unary Lists.size t)) :=
  (mappedSize old p .zero).symmEq.eqTrans
    ((mapOne Lists.size past).eqTrans (mappedSize new t .zero))
end View

end TimeTravelZF.Inaccessible.Deduction
