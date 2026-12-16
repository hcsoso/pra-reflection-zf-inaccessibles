import TimeTravelZF.TripAgreementScopedRoot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
open Joint (valid mask)

theorem riseDone (s g x y : Term n) :
    (Rows.done s g x y).weaken = Rows.done (rise s) (rise g) (rise x) (rise y) := by
  simp only [Rows.done,Rows.positions,aligned,Inputs.passes,bad,bundle,size,pair,Formula.weaken,
    Formula.rename,rise,Term.rename_binary,Term.rename_unary,Term.rename_zero]

def liveReads (s g x y : Term n) : Reads s (size x) x y (Rows.done s g x y) where
  get := by
    intro Γ i rows lt
    exact Rows.recovered rows (replaceBound (.conjLeft rows) (.refl _) lt)

def maskReads (s g x y : Term n) :
    Reads Joint.probe (size x) (mask x) (mask y) (Rows.done s g x y) where
  get := by
    intro Γ i rows lt
    have len := (Proof.conjLeft rows).eqTrans (Proof.conjLeft (Proof.conjRight rows)).symmEq
    exact Occurrence.transport (Joint.marked lt).symmEq
      (Joint.marked (replaceBound len (.refl _) lt)).symmEq Joint.probeOne

def fromRows (rows : Proof Δ (Rows.done s g x y)) (sc : Proof Δ (fitsAt (size x) f)) :
    Proof Δ (valid (embedded f) (embedded f) s x y) := by
  have eq : rise (size x) = size (rise x) := by simp only [size,rise,Term.rename_unary]
  refine .conjIntro (root (s := s) (x := x) (y := y) sc rows ?_)
    (root (s := Joint.probe) (x := mask x) (y := mask y) sc rows ?_)
  · rw [riseDone,eq]
    exact liveReads _ _ _ _
  · rw [riseDone,eq,Joint.riseProbe,Joint.riseMask,Joint.riseMask]
    exact maskReads _ _ _ _

def equality (e : Proof Δ (.eq f g)) (old : Proof Δ (valid g g s x y)) :
    Proof Δ (valid f f s x y) :=
  .conjIntro (Relabel.recodeBoth e (.conjLeft old)) (Relabel.recodeBoth e (.conjRight old))

def once (rows : Proof Δ (Rows.done s g x y)) (sc : Proof Δ (fitsAt (.unary .succ (size x)) f)) :
    let body := tagTerm 10 (embedded f)
    Proof Δ (valid body body s x y) :=
  equality (embedExists f).symmEq (fromRows rows (formExists sc))

def twice (rows : Proof Δ (Rows.done s g x y))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size x))) f)) :
    let body := tagTerm 10 (tagTerm 10 (embedded f))
    Proof Δ (valid body body s x y) :=
  equality (mapTwo .nodeCode (.refl _) (embedExists f).symmEq) (once rows (formExists sc))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
