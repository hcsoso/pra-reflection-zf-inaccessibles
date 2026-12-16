import TimeTravelZF.TripAgreementProofTreeDepthLedgerEquality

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

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
include old joint

def graph {idx : Nat} (small : idx < 5) (denied : Proof Δ (mem ctx (neg (tagTerm idx f))))
    (safe : Proof Δ (Guard.returned N p s log stack trees ctx ann refs cs (tagTerm idx f) x
      (atom w (tagTerm idx f) x)))
    (e : Proof Δ (Facts.entry labels s w (tagTerm idx f) x)) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm idx f) x
      (atom w (tagTerm idx f) x)) :=
  .conjIntro safe (.conjIntro (Deep.graph old (Joint.sound joint) small x denied)
    (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint)) denied
      (atomValid small) (TreeCheck.leaf (by omega) e)))

def pathReturn (denied : Proof Δ (mem ctx (neg (tagTerm 2 f)))) :
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm 2 f) Cert.Vault.pathArg
      (atom w (tagTerm 2 f) Cert.Vault.pathArg)) :=
  graph old joint (by decide) denied (Guard.plain old (Joint.guard joint) (.inr rfl) _ denied)
    (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))

def cover (hit : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a b)))) :
    let arg := Exit.get ctx xs (tagTerm 3 b)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 1 a b) arg
      (atom w (joinCode 1 a b) arg)) := by
  have roof := Facts.lookupRoof old (State.active (Joint.book joint)) hit
  exact graph old joint (by decide) denied (Guard.cover old (Joint.guard joint) hit denied)
    (memberEntry (.conjLeft roof) (Member.covered (.conjRight roof)))

def eqReturn (h : Proof Δ (Facts.equalPoints s (Facts.pt w a) (Facts.pt w b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 0 a b)))) :
    let arg : Term n := Cert.Vault.pathArg
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 0 a b) arg
      (atom w (joinCode 0 a b) arg)) :=
  graph old joint (by decide) denied (Guard.plain old (Joint.guard joint) (.inl rfl) _ denied)
    (Facts.eqEntry _ h)

def reflexive (denied : Proof Δ (mem ctx (neg (joinCode 0 a a)))) :
    let arg : Term n := Cert.Vault.pathArg
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 0 a a) arg
      (atom w (joinCode 0 a a) arg)) := by
  have pts := Facts.deniedPair (idx := 0) old (by decide) denied
  exact eqReturn old joint (.conjIntro (.conjLeft pts) (.conjIntro (.conjRight pts)
    (reflex s (.refl _)))) denied

def eqCoord (l : Proof Δ (mem ctx (joinCode 0 a b))) (r : Proof Δ (mem ctx (joinCode 0 a c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 0 b c)))) :
    let arg : Term n := Cert.Vault.pathArg
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 0 b c) arg
      (atom w (joinCode 0 b c) arg)) := by
  have rows := State.active (Joint.book joint)
  have left := Proof.conjRight (Facts.lookupEq old rows l)
  have right := Proof.conjRight (Facts.lookupEq old rows r)
  exact eqReturn old joint (.conjIntro (.conjLeft left) (.conjIntro (.conjLeft right)
    (transitive (reverse (.conjRight left)) (.conjRight right)))) denied

def eqMember (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 b c)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a c)))) :
    let arg := Exit.get ctx xs (joinCode 1 b c)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 1 a c) arg
      (atom w (joinCode 1 a c) arg)) := by
  have rows := State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  have pos := Proof.conjRight (Facts.deniedPair (idx := 1) old (by decide) denied)
  exact graph old joint (by decide) denied (Guard.equality old (Joint.guard joint) hit denied)
    (memberEntry pos (Member.subject (.conjLeft e) (.conjRight (.conjRight e))
      (Facts.lookupMember old rows hit)))

def eqContainer (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 c b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 c a)))) :
    let arg := Exit.get ctx xs (joinCode 1 c b)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (joinCode 1 c a) arg
      (atom w (joinCode 1 c a) arg)) := by
  have rows := State.active (Joint.book joint)
  have e := Facts.lookupEq old rows eq
  exact graph old joint (by decide) denied (Guard.equality old (Joint.guard joint) hit denied)
    (memberEntry (.conjLeft e) (Member.target (reverse (.conjRight (.conjRight e)))
      (Facts.lookupMember old rows hit)))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
