import TimeTravelZF.TripAgreementProofTreeDepthLedgerCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Facts
def closeRow (w b : Term n) (a : Num) :
    Proof Δ (.eq (level w (joinCode 5 (val (num a)) b)) (Truth.value w a)) := by
  have e := (Fusion.Form.start (Δ := Δ) true (joinCode 5 (val (num a)) b) (Env.nums w)).eqTrans
    (Fusion.Form.sourceRow _ _ _)
  have d := (tailEqOf e).eqTrans (tailEq _ _)
  have q := (mapTwo Library.Partial.closeCode (pairFields.left (Γ := Δ) (val (num a)) b)
    (.refl (pair (.zero : Term n) (Env.nums w)))).eqTrans (Library.Partial.known w a)
  exact (tailEqOf (d.eqTrans q)).eqTrans (tailEq _ _)

def changeMember (src : Proof Δ (.eq i a)) (dst : Proof Δ (.eq j b))
    (h : Proof Δ (Member.valid labels s i j x)) : Proof Δ (Member.valid labels s a b x) := by
  have atB := Member.target (reflex s dst) h
  exact .conjIntro (.conjLeft atB) (Member.map (.refl _) (.refl _) (.conjRight atB)
    (fun p => .conjIntro (.conjLeft p)
      (Subject.change (PRA.under _ (PRA.under _ src)) (.refl _) (.refl _) (.conjRight p))))

def rowAt {a : Num} (eq : Proof Δ (.eq (val (num a)) d))
    (h : Proof Δ (Subject.valid labels s (pt w b) x (Truth.value w a))) :
    Proof Δ (entry labels s w (joinCode 5 d b) x) := by
  have same := mapTwo (Library.Partial.Walk.run true)
    (mapTwo .nodeCode (Proof.refl (.numeral 5)) (mapTwo .pairCode eq (.refl b))) (.refl (Env.nums w))
  have shift := (closeRow w b a).symmEq.eqTrans (tailEqOf (tailEqOf same))
  exact .conjIntro (inactive (by decide)) <| .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _
      (Subject.change (mapTwo getDefault (.refl _) (rightField 5 _ _).symmEq) (.refl _)
        shift h)))))

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
include old ok

def lookupMember (hit : Proof Δ (mem ctx (joinCode 1 b a))) :
    Proof Δ (Member.valid labels s (pt w b) (pt w a) (Exit.get ctx xs (joinCode 1 b a))) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := TreeCheck.read (Proof.conjLeft data) (TreeCheck.select ok hit)
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjLeft root))) (headEq _ _)
  exact changeMember (mapTwo getDefault eq (leftField 1 _ _)) (mapTwo getDefault eq (rightField 1 _ _))
    (.conjRight h)

def lookupBank (hit : Proof Δ (mem ctx (tagTerm 4 a))) :
    Proof Δ (supply labels s (pt w a)) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := Proof.conjLeft (TreeCheck.read (Proof.conjLeft data) (TreeCheck.select ok hit))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight root)))) (headEq _ _)
  have addr := mapTwo getDefault eq (tailEq (.numeral 4) a)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ addr) (.conjLeft h))
    (moveTag (reflex s addr) (.conjRight h))

def lookupRow {c : Num} (hit : Proof Δ (mem ctx (joinCode 5 (val (num c)) a))) :
    Proof Δ (Subject.valid labels s (pt w a) (Exit.get ctx xs (joinCode 5 (val (num c)) a))
      (Truth.value w c)) := by
  have data := Store.lookup old hit
  have eq := Proof.conjRight data
  have root := Proof.conjLeft (TreeCheck.read (Proof.conjLeft data) (TreeCheck.select ok hit))
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight root)))) (headEq _ _)
  have numEq := Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq
    (Proof.refl (joinCode 5 (val (num c)) a))
  exact Subject.change (mapTwo getDefault (Proof.conjLeft eq).symmEq (rightField 5 _ _)) (.refl _)
    ((tailEqOf (tailEqOf numEq)).eqTrans (closeRow _ _ c)) h
end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
