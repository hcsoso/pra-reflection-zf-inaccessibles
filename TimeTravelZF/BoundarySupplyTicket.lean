import TimeTravelZF.BoundarySupplyInitial
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
open Anchor Lowering Exit Reindex Placement Funding Annotation
variable {table frame deps : Term n}

/-- For an ordinary call, even a zero subtree code must pass the record check. -/
def useAt (N table s y z j b c u v pc f l : Term n) :=
  Formula.conj (recordAt N table u j pc f l) (Denials.live N s y z j b c u v f)

def ticket (N table s f x t : Term n) :=
  Formula.conj (.eq x (Mixed.payload t))
    (useAt N table s (keyDot t) (markDot t) (Annotation.origin t) (keyData t) (markData t)
      (Annotation.page t) (Annotation.pivot t) (counter t) f (Annotation.left t))

def schema : Formula 13 := useAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)

theorem schemaFree : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 800000 in
theorem unfoldItems (N p s y z j b c u v idxPC f l : Term n) :
    schema.subst (Mixed.items N p s y z j b c u v idxPC f l) = useAt N p s y z j b c u v idxPC f l := by
  simp only [schema,Mixed.items,useAt,recordAt,Denials.live,Denials.held,Travel.slot,
    Placement.part,tailAt,Placement.entries,drop,cat,Internal.lower,required,cost,Funding.reserve,Travel.plus,
    depth,demand,summary,Travel.width,Travel.dots,Travel.same,Travel.graph,Travel.stamp,Travel.credit,Travel.history,Travel.snoc,size,TreeScan.push,fst,snd,pair,
    Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,
    Term.subst,Fin.cases_zero]
  rfl

variable {idxPC : Term n}

def construct (w d : Term n) (h : Proof Δ (useAt N p s y z j b c u v idxPC f l)) :
    Proof Δ (ticket N p s f (denial y z (dest l idxPC w) d) (Annotation.encode y z j b c u v idxPC l w d)) := by
  let ann := Annotation.encode y z j b c u v idxPC l w d
  have e0 := Proof.refl (Δ := Δ) ann
  have e1 := Annotation.tail e0
  have e2 := Annotation.tail e1
  have e3 := Annotation.tail e2
  have e4 := Annotation.tail e3
  have e5 := Annotation.tail e4
  have e6 := Annotation.tail e5
  have e7 := Annotation.tail e6
  have e8 := Annotation.tail e7
  have e9 := Annotation.tail e8
  have e10 := Annotation.tail e9
  have br := mapThree .ifZero (Annotation.head e8) (Annotation.head e9)
    (mapTwo branchCode (Annotation.head e7) (Annotation.head e9))
  have payload := mapTwo .pairCode br e10
  have code := mapTwo .nodeCode (.refl (.numeral 6))
    (mapTwo .pairCode (Annotation.head e0) (mapTwo .pairCode (Annotation.head e1) payload))
  refine .conjIntro code.symmEq ?_
  rw [← unfoldItems] at h ⊢
  refine Annotation.transport schemaFree ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq (Annotation.head e0).symmEq (consEq (Annotation.head e1).symmEq (consEq (Annotation.head e2).symmEq
    (consEq (Annotation.head e3).symmEq (consEq (Annotation.head e4).symmEq (consEq (Annotation.head e5).symmEq
    (consEq (Annotation.head e6).symmEq (consEq (Annotation.head e7).symmEq (consEq (.refl _)
    (consEq (Annotation.head e8).symmEq (fun i => Fin.elim0 i)))))))))))))


def toZF (ok : Proof Δ (ticket N (Reindex.tableAt p) s f x t)) :
    Proof Δ (Mixed.ticket N p s f x t) := by
  have value := Proof.conjRight ok
  have saved := asZF (Proof.conjLeft value)
  exact .conjIntro (.conjLeft ok) (.conjIntro (.conjLeft saved)
    (.conjIntro (.impIntro (PRA.under _ saved)) (.conjRight value)))

def reference (log f ctx ann kids : Term n) := Links.ref (size log) f ctx ann kids
def append (log t r : Term n) := Travel.snoc log (Links.target t r)

def sourceEq (log f ctx ann kids : Term n) :
    Proof Δ (.eq (sourceF (reference log f ctx ann kids)) f) :=
  (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)

def atEnd (log f ctx ann kids t : Term n) :
    let r := reference log f ctx ann kids
    let next := append log t r
    Proof Δ (pointsTo next (size next) f t r) := by
  let r := reference log f ctx ann kids
  let row := Links.target t r
  have key : Proof Δ (.eq (Links.number r) (size log)) := pairFields.left _ _
  have hit := (mapTwo Lists.lookup (.refl (Travel.snoc log row)) key).eqTrans (Travel.Birth.last log row)
  have lt := replaceBound (Travel.Birth.length log row).symmEq (mapOne .succ key.symmEq)
    (withinSelf (.unary .succ (size log)))
  exact .conjIntro lt (.conjIntro hit (formulaEq (sourceEq _ _ _ _ _).symmEq))

end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
