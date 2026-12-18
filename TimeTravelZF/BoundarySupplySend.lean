import TimeTravelZF.BoundarySupplyCarry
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

/-- The saved owner of a bank leaf is ordinary. This is what allows
uniform addition on this particular evidence, even though a physical
copy fixes permanent slots. -/
def ownerOrdinary (shape : Proof Δ (.eq z (tokenShape k))) :
    Proof Δ (Internal.lower (Bank.owner z) (.numeral k)) := by
  have one := (addSucc (Δ := Δ) (.numeral k) .zero).eqTrans (mapOne .succ (addZero _))
  exact replaceBound (tokenOwner shape).symmEq (.refl _)
    (fitOfGap ((addSucc (.numeral k) .one).eqTrans (mapOne .succ one)))

def ordinaryAgain (u : Term n) (high : Proof Δ (Internal.lower (Bank.owner z) (.numeral k))) :
    Proof Δ (Internal.lower (Bank.owner (token k u z)) (.numeral k)) :=
  replaceBound ((ownerEq k u z).eqTrans (Permanent.shifted (Merge.count u) high)).symmEq
    (.refl _) (extendBound (fitOfGap (addComm (Bank.owner z) (Merge.count u))) high)

def sendArgument (u d : Term n) (high : Proof Δ (Internal.lower (Bank.owner z) (.numeral k)))
    (ej : Proof Δ (.eq j i)) :
    Proof Δ (.eq (.binary sendCode (Bank.argument d j z) (Merge.count u))
      (Bank.argument (offset u d) i (token k u z))) := by
  let m := Merge.count u
  let path := Bank.trace d j
  let left := tagTerm 1 (TreeScan.push (Bank.owner z) path)
  let right := tagTerm 1 path
  have head := (addAssoc (Δ := Δ) m d j).symmEq.eqTrans (mapTwo .add (.refl _) ej)
  have own := (Permanent.shifted m high).symmEq.eqTrans (ownerEq k u z).symmEq
  have trail := (Ledger.shiftTrace (Δ := Δ) d j m).eqTrans (Ledger.traceEq _ ej)
  have mem := (Travel.Multi.sendRow (TreeScan.push (Bank.owner z) path) m).eqTrans
    (mapTwo .nodeCode (.refl _) ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode own trail)))
  have row := (Travel.Multi.sendRow path m).eqTrans (mapTwo .nodeCode (.refl _) trail)
  have body := (sendPair left right m).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode mem row))
  exact (Travel.Multi.sendObj (plus d j) (evidencePair left right) m).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode head body))

def handoff (k : Nat) (policy : Program 3) (g i L w a z log u index receiver l A B c C D : Term n)
    (term : Aux.Num) :=
  let d := width k (debit (now k policy g i).board)
  let j := Truth.value w term
  let next := Truth.value (frame k u w) term
  Formula.conj (delivered k policy g i L w a z log u index receiver l A B c C D term)
    (.conj (Internal.lower (Bank.owner (token k u z)) (.numeral k))
      (.eq (.binary sendCode (Bank.argument d j z) (Merge.count u))
        (Bank.argument (offset u d) next (token k u z))))

variable {index : Term n}

def opening
    (init : Proof Δ (conditions k PC EnvCode Values fallback p idx term depth nums Γ))
    (res : Proof Δ (played log k PC EnvCode Values fallback p idx term))
    (seen : let pol := dispatchAt k PC EnvCode Values fallback
            let g := SourceBudget.input k p
            let w := Term.ternary EnvCode .one (reg k pol g .one) g
            Proof Δ (observed k pol g .one (pad labels 5) w (.numeral idx) (Truth.value w term)
              u receiver l A B c C D index)) :
    let pol := dispatchAt k PC EnvCode Values fallback
    let g := SourceBudget.input k p
    let v := cutReg k PC EnvCode Values fallback p
    let pc := Term.ternary PC .one v g
    let w := Term.ternary EnvCode .one v g
    let xs := Term.ternary Values .one v g
    Proof Δ (handoff k pol g .one (pad labels 5) w (.numeral idx) (bankToken pc xs idx) log u index
      receiver l A B c C D term) := by
  let g := SourceBudget.input k p
  let v := cutReg k PC EnvCode Values fallback p
  let pc := Term.ternary PC .one v g
  let xs := Term.ternary Values .one v g
  have shape : Proof Δ (.eq (bankToken pc xs idx) (tokenShape k)) :=
    Travel.Exit.getEq (Proof.conjLeft (Proof.conjRight init))
  have high := ownerOrdinary shape
  exact .conjIntro (openReply init res seen) (.conjIntro (ordinaryAgain u high)
    (sendArgument u _ high (numbers k u _ term)))

end Paste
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
