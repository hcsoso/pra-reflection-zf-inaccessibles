import TimeTravelZF.TripAgreementWidthDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}

open WidthScan.Compiler (rawValid Matrix Bases)
variable {x y u v d e : Term n}

def compare (paths : Rules s t) (head : Proof Δ (Align.head s t x y u v))
    (src : Proof Δ (fitsAt e a))
    (left : Proof Δ (fitsAt d (.binary (formulaRename s) a u)))
    (right : Proof Δ (fitsAt d (.binary (formulaRename t) a v)))
    (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hy : Proof Δ (Internal.lower d (.unary .succ y))) :
    Proof Δ (rawValid (Compare.output x y (.binary (formulaRename s) a u)
      (.binary (formulaRename t) a v)) d) := by
  let A := Term.binary (formulaRename s) a u
  let B := Term.binary (formulaRename t) a v
  let m := Term.binary .pairCode A B
  let w : Params (Term n) := ⟨a,Rename.key a u,Rename.key a v,x,y,m,m,d,e,.zero⟩
  have l : Proof Δ (.eq A (w.lhs s t a)) :=
    (Rename.launch s a u).eqTrans (zeroBranch _ _).symmEq
  have r : Proof Δ (.eq B (w.rhs s t a)) :=
    (Rename.launch t a v).eqTrans (zeroBranch _ _).symmEq
  have du := (mapTwo (Δ := Δ) .sub (pairFields.left a u) (.refl a)).eqTrans
    ((diffSelf _).eqTrans (diffSelf m).symmEq)
  have dv := (mapTwo (Δ := Δ) .sub (pairFields.left a v) (.refl a)).eqTrans
    ((diffSelf _).eqTrans (diffSelf m).symmEq)
  have hd := Align.move (.refl x) (.refl y)
    (mapTwo s (.refl .zero) (pairFields.right a u).symmEq)
    (mapTwo t (.refl .zero) (pairFields.right a v).symmEq) head
  have init := Compare.initial (Δ := Δ) x y m
  have h : Info Δ s t w a :=
    ⟨src,fitMove l left,fitMove r right,Rename.initial _ _,Rename.initial _ _,du,dv,hd,
      ⟨⟨withinSelf _,.refl _,.refl _⟩,replaceBound (.refl _) (mapTwo .pairCode l r) (withinSelf m)⟩⟩
  have proof := uniform paths ⟨h,
    replaceBound (.refl _) (mapOne .succ init.left.symmEq) hx,
    replaceBound (.refl _) (mapOne .succ init.right.symmEq) hy⟩
  have entry := mapTwo (paramCourse Compare.step)
    (mapTwo .pairCode (mapTwo .pairCode l r) (.refl m)) (.refl (Compare.key x y m))
  exact WidthScan.Compiler.moveRaw ((Compare.start x y A B).eqTrans entry).symmEq (.refl _) proof

def Aligned := ∀ {s t : Program 2}, Align.Tail s t → Rules s t

def instances (H : Aligned) : Matrix := by
  intro n Γ d x y a src hx hy
  exact compare (H Align.instTail) (Align.instHead x y) src
    (Inst.scope src hx) (Inst.scope src hy) hx hy

def mapped (H : Aligned) : WidthScan.Compiler.Selection.Mapped := by
  intro n Γ s t a k d tail head src l r live
  exact compare (H tail) head src l r live (withinPrev live)

def bases (H : Aligned) (rep : WidthScan.Compiler.Base 8 Source.replacementBase) : Bases :=
  ⟨instances H, WidthScan.Compiler.Selection.base (mapped H), rep⟩

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
