import TimeTravelZF.MatchDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}

variable {x y u v d e : Term n}

def compare (paths : Rules q s t) (head : Proof Δ (Align.head s t x y u v))
    (src : Proof Δ (fitsAt e a))
    (left : Proof Δ (fitsAt d (.binary (formulaRename s) a u)))
    (right : Proof Δ (fitsAt d (.binary (formulaRename t) a v))) :
    Proof Δ (Compare.certified q x y (.binary (formulaRename s) a u)
      (.binary (formulaRename t) a v)) := by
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
  refine Compare.finish (validChange l r ?_)
  exact transport (.refl _) (mapTwo .nodeCode (Compare.sameEq init.left.symmEq init.right.symmEq)
    (.refl _)) (uniform paths h)

def instances (extra : Program 3) : Compare.Instances (Clauses.checker extra) := by
  intro m Γ d x y a src hx hy
  exact compare (rules extra Align.instTail) (Align.instHead x y) src
    (Inst.scope src hx) (Inst.scope src hy)

def assemble {extra : Program 3} (schemas : Raise.Proofs (Clauses.checker extra)) :
    rows (Clauses.checker extra) :=
  Compare.assemble (extra := Clauses.books extra) schemas (instances extra)

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
