import TimeTravelZF.TripAgreementProofTreePathSealApply
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealContext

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

namespace Seal
variable {tape bound e yes : Term n}
variable {dst more limit : Term n}

namespace Tree
open Context (usable)
open Track.Batch (noteAt)
open Cert (sent)

def returnSchema : Formula 6 := ok (.var 3) (.var 4) (.var 5) (Mixed.boardFor (.var 0) (.var 1)) (.var 2)
def returnArgs (s t c labels tape bound : Term n) : Fin 6 → Term n :=
  Fin.cases s (Fin.cases t (Fin.cases c (Fin.cases labels (Fin.cases tape (Fin.cases bound Fin.elim0)))))
theorem returnSub (s t c labels tape bound : Term n) :
    returnSchema.subst (returnArgs s t c labels tape bound) = ok labels tape bound (Mixed.boardFor s t) c := by
  simp only [returnSchema,ok,value,Mixed.boardFor,Travel.result,Travel.fields,
    Annotation.keyData,Annotation.markData,Annotation.page,Annotation.pivot,Annotation.markDot,origin,
    pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_one,Term.subst]
  rfl

def retarget (e : Proof Δ (.eq t a)) (h : Proof Δ (ok labels tape bound (Mixed.boardFor s t) c)) :
    Proof Δ (ok labels tape bound (Mixed.boardFor s a) c) := by
  rw [← returnSub] at h ⊢
  exact Annotation.transport (.eq _ _) (consEq (.refl _) (consEq e
    (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun j => Fin.elim0 j))))))) h

def invoke (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (board : Proof Δ (Color.Checked.state s))
    (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (denied : Proof Δ (mem ctx (neg f))) (arg : Proof Δ (usable N p s log y f x c))
    (facts : Proof Δ (TreeCheck.ok labels s c)) (h : Proof Δ (ok labels tape bound s c))
    (pastFacts : let t := pick ctx ann (neg f)
                 let r := pick ctx refs (neg f)
                 Proof Δ (TreeCheck.aligned labels (view s (Annotation.page t)) (Links.context r)
                   (Annotation.deps t) (Env.get trees (Links.number r))))
    (saved : let t := pick ctx ann (neg f)
             let r := pick ctx refs (neg f)
             Proof Δ (aligned labels tape bound (view s (Annotation.page t)) (Links.context r)
               (Annotation.deps t) (Env.get trees (Links.number r)))) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    Proof Δ (aligned labels tape bound (Mixed.boardFor s t) (push (sourceF r) (Links.context r))
      (push (sent (origin t) x) (Annotation.deps t))
      (push (.binary Path.Copy.applyCode (pick ctx cs (neg f)) c) (Env.get trees (Links.number r)))) := by
  have rows := Proof.conjRight (Proof.conjLeft old)
  have caller := Track.fromPending (selectedCall rows denied)
  have site := (Track.read (Proof.conjLeft caller)).acc.index
  have data := Store.fetch (Proof.conjLeft (Proof.conjRight old)) site
  have e := Context.sameSelection rows (Proof.conjRight (Proof.conjRight (Proof.conjRight old))) denied
  have live := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft caller))))
  have past := (Denials.useLive live).past
  exact add (Keep.resume _ _ _ _ _ (.conjLeft data) (Stay.saved sync board (Color.slotMem past)) pastFacts saved)
    (retarget (.conjLeft e) (Path.SealCopy.applyAt (Context.select (Store.current old) denied) arg board facts h))



end Tree
end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
