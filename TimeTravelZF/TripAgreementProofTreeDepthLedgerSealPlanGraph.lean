import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGraph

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def graphReturn {q : Nat} (small : q < 5)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (tagTerm q f))))
    (joint : Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm q f) x
      (atom w (tagTerm q f) x)))
    (seen : Proof Δ (Facts.entry labels s w (tagTerm q f) x))
    (phys : Proof Δ (Physical.ok s (atom w (tagTerm q f) x)))
    (record : Proof Δ (Tree.ok labels tape (size tape) s (atom w (tagTerm q f) x))) :
    let t := pick ctx ann (neg (tagTerm q f))
    let r := pick ctx refs (neg (tagTerm q f))
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg (tagTerm q f))) (atom w (tagTerm q f) x)
    Proof Δ (completeAt labels tape N p s log stack trees t r x out) :=
  finishInstance ok old denied (atomValid small) joint (TreeCheck.leaf (by omega) seen) phys record

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
include old ok

def pathReturn (edge : Proof Δ (Physical.ok s (atom w (tagTerm 2 f) Cert.Vault.pathArg))) (denied : Proof Δ (mem ctx (neg (tagTerm 2 f)))) :
    let f := tagTerm 2 f
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  exact graphReturn (by decide) old ok denied (Ledger.pathReturn old joint denied)
    (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
    (edge) (Tree.leaf (by decide) (inactive (j := 1) (by decide)))

def reflexive (denied : Proof Δ (mem ctx (neg (joinCode 0 a a)))) :
    let f := joinCode 0 a a
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  have pts := Facts.deniedPair (idx := 0) old (by decide) denied
  exact graphReturn (by decide) old ok denied (Ledger.reflexive old joint denied)
    (Facts.eqEntry _ (.conjIntro (.conjLeft pts) (.conjIntro (.conjRight pts)
    (reflex s (.refl _)))))
    (Physical.reflexive old (Joint.diag joint) denied) (Tree.leaf (by decide) (inactive (j := 1) (by decide)))

def eqCoord (l : Proof Δ (mem ctx (joinCode 0 a b))) (r : Proof Δ (mem ctx (joinCode 0 a c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 0 b c)))) :
    let f := joinCode 0 b c
    let arg := Cert.Vault.pathArg
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ok))
  have good := Physical.State.active P
  have board := Physical.State.board P
  have rows := Ledger.State.active (Joint.book joint)
  have left := Proof.conjRight (Facts.lookupEq old rows l)
  have right := Proof.conjRight (Facts.lookupEq old rows r)
  exact graphReturn (by decide) old ok denied (Ledger.eqCoord old joint l r denied)
    (Facts.eqEntry _ (.conjIntro (.conjLeft left) (.conjIntro (.conjLeft right)
    (transitive (reverse (.conjRight left)) (.conjRight right)))))
    (Physical.eqCoord old good board l r) (Tree.leaf (by decide) (inactive (j := 1) (by decide)))

def cover (below : Proof Δ (mem ctx (joinCode 2 a b))) (hit : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a b)))) :
    let f := joinCode 1 a b
    let arg := Exit.get ctx xs (tagTerm 3 b)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ok))
  have good := Physical.State.active P
  have roof := Facts.lookupRoof old (Ledger.State.active (Joint.book joint)) hit
  exact graphReturn (by decide) old ok denied (Ledger.cover old joint hit denied)
    (memberEntry (.conjLeft roof) (Member.covered (.conjRight roof)))
    (Physical.cover old good below) (Graph.roof (.conjRight roof))

def eqMember (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 b c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a c)))) :
    let f := joinCode 1 a c
    let arg := Exit.get ctx xs (joinCode 1 b c)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ok))
  have good := Physical.State.active P
  have board := Physical.State.board P
  have rows := Ledger.State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  have pos := Proof.conjRight (Facts.deniedPair (idx := 1) old (by decide) denied)
  have color := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Ledger.State.boards (Joint.book joint))))
  have rev := Graph.reverseEq board (Physical.lookupSame old good eq)
  have recd := Graph.lookup old (Seal.State.active (.conjLeft (.conjRight ok))) hit
  exact graphReturn (by decide) old ok denied (Ledger.eqMember old joint eq hit denied)
    (memberEntry pos (Member.subject (.conjLeft e) (.conjRight (.conjRight e))
      (Facts.lookupMember old rows hit)))
    (Physical.eqMember old good board eq hit) (Graph.emit (reroute color board rev (Joint.diag joint pos) (.refl _) recd))

def eqContainer (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 c b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 c a)))) :
    let f := joinCode 1 c a
    let arg := Exit.get ctx xs (joinCode 1 c b)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (atom w f arg)
    Proof Δ (completeAt labels tape N p s log stack trees (pick ctx ann (neg f))
      (pick ctx refs (neg f)) arg out) := by
  have joint := Proof.conjLeft (Proof.conjLeft ok)
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ok))
  have good := Physical.State.active P
  have board := Physical.State.board P
  have rows := Ledger.State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  have color := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Ledger.State.boards (Joint.book joint))))
  have rev := Graph.reverseEq board (Physical.lookupSame old good eq)
  have recd := Graph.lookup old (Seal.State.active (.conjLeft (.conjRight ok))) hit
  have pos := Proof.conjLeft (Facts.deniedPair (idx := 1) old (by decide) denied)
  exact graphReturn (by decide) old ok denied (Ledger.eqContainer old joint eq hit denied)
    (memberEntry (.conjLeft e) (Member.target (reverse (.conjRight (.conjRight e)))
      (Facts.lookupMember old rows hit)))
    (Physical.eqContainer old good board eq hit) (Graph.emit (reroute color board (Joint.diag joint pos) rev (.refl _) recd))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
