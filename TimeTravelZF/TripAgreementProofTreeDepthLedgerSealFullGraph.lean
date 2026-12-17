import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullCalcCases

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def emit (h : Proof Δ (Geometry.needed labels s (Facts.pt w a) (Facts.pt w b) x)) :
    Proof Δ (Geometry.ok labels s (atom w (joinCode 1 a b) x)) :=
  Geometry.leaf (by decide) (.conjIntro (.impIntro (PRA.under _ (Geometry.change
    (mapTwo getDefault (.refl _) (leftField 1 a b).symmEq)
    (mapTwo getDefault (.refl _) (rightField 1 a b).symmEq) (.refl _) h)))
    (.conjIntro (inactive (i := 1) (j := 4) (by decide)) (inactive (i := 1) (j := 5) (by decide))))

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
include old ok

def pathReturn (edge : Proof Δ (Physical.ok s (atom w (tagTerm 2 f) Cert.Vault.pathArg))) (denied : Proof Δ (mem ctx (neg (tagTerm 2 f)))) :
    let f := tagTerm 2 f
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
    (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
    (LeftPlan.pathReturn old (.conjLeft ok) edge denied)

def reflexive (denied : Proof Δ (mem ctx (neg (joinCode 0 a a)))) :
    let f := joinCode 0 a a
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have pts := Facts.deniedPair (idx := 0) old (by decide) denied
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (Facts.eqEntry _ (.conjIntro (.conjLeft pts) (.conjIntro (.conjRight pts)
    (reflex s (.refl _))))))
    (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
    (LeftPlan.reflexive old (.conjLeft ok) denied)

def eqCoord (l : Proof Δ (mem ctx (joinCode 0 a b))) (r : Proof Δ (mem ctx (joinCode 0 a c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 0 b c)))) :
    let f := joinCode 0 b c
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have rows := Ledger.State.active (Joint.book joint)
  have left := Proof.conjRight (Facts.lookupEq old rows l)
  have right := Proof.conjRight (Facts.lookupEq old rows r)
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (Facts.eqEntry _ (.conjIntro (.conjLeft left) (.conjIntro (.conjLeft right)
    (transitive (reverse (.conjRight left)) (.conjRight right))))))
    (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
    (LeftPlan.eqCoord old (.conjLeft ok) l r denied)

def cover (below : Proof Δ (mem ctx (joinCode 2 a b))) (hit : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a b)))) :
    let f := joinCode 1 a b
    let arg := Exit.get ctx xs (tagTerm 3 b)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have roof := Facts.lookupRoof old (Ledger.State.active (Joint.book joint)) hit
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (memberEntry (.conjLeft roof) (Member.covered (.conjRight roof))))
    (Inspect.leaf (by decide) (Atomic.ofMember (Atomic.roof (Inspect.lookup old (.conjRight (Joint.guard joint)) hit))))
    (emit (.impIntro (.absurd (.impElim (.succNotZero .zero)
      ((PRA.under _ (Proof.conjRight roof).symmEq).eqTrans assumeEq)))))
    (LeftPlan.cover old (.conjLeft ok) below hit denied)

def eqMember (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 b c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a c)))) :
    let f := joinCode 1 a c
    let arg := Exit.get ctx xs (joinCode 1 b c)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft ok)))
  have good := Physical.State.active P
  have board := Physical.State.board P
  have rows := Ledger.State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  have pos := Proof.conjRight (Facts.deniedPair (idx := 1) old (by decide) denied)
  have color := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Ledger.State.boards (Joint.book joint))))
  have rev := Graph.reverseEq board (Physical.lookupSame old good eq)
  have recd := Geometry.lookupMember old (Geometry.State.active (.conjRight (.conjRight ok))) hit
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (memberEntry pos (Member.subject (.conjLeft e) (.conjRight (.conjRight e))
      (Facts.lookupMember old rows hit))))
    (Inspect.leaf (by decide) (Atomic.transfer
      ⟨.refl _,fun h => h,fun h => h⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq)
      (Inspect.lookup old (.conjRight (Joint.guard joint)) hit)))
    (emit (Geometry.memberTransfer color board rev (Joint.diag joint pos)
      (.refl _) recd))
    (LeftPlan.eqMember old (.conjLeft ok) eq hit denied)

def eqContainer (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 c b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 c a)))) :
    let f := joinCode 1 c a
    let arg := Exit.get ctx xs (joinCode 1 c b)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft ok)))
  have good := Physical.State.active P
  have board := Physical.State.board P
  have rows := Ledger.State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  have color := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Ledger.State.boards (Joint.book joint))))
  have rev := Graph.reverseEq board (Physical.lookupSame old good eq)
  have recd := Geometry.lookupMember old (Geometry.State.active (.conjRight (.conjRight ok))) hit
  have pos := Proof.conjLeft (Facts.deniedPair (idx := 1) old (by decide) denied)
  exact finish ok old denied (atomValid (by decide))
    (TreeCheck.leaf (by decide)
      (memberEntry (.conjLeft e) (Member.target (reverse (.conjRight (.conjRight e)))
      (Facts.lookupMember old rows hit))))
    (Inspect.leaf (by decide) (Atomic.transfer
      ⟨.refl _,fun h => h,fun h => h⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq)
      (Inspect.lookup old (.conjRight (Joint.guard joint)) hit)))
    (emit (Geometry.memberTransfer color board (Joint.diag joint pos) rev
      (.refl _) recd))
    (LeftPlan.eqContainer old (.conjLeft ok) eq hit denied)

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
