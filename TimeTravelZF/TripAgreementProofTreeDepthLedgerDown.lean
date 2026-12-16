import TimeTravelZF.TripAgreementProofTreeDepthLedgerLookup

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

open Cert (sent)
def returned (labels s log trees ctx ann refs cs f arg c : Term n) :=
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  state labels (Mixed.boardFor s t) log trees (push (sourceF r) (Links.context r))
    (push (sent (origin t) arg) (Annotation.deps t)) (push out (Env.get trees (Links.number r)))

def together (labels N p s log stack trees ctx ann refs cs f arg c : Term n) :=
  Formula.conj (Guard.returned N p s log stack trees ctx ann refs cs f arg c)
    (.conj (Deep.returned log trees ctx ann refs cs f arg c)
      (returned labels s log trees ctx ann refs cs f arg c))

def bankTree (h : Proof Δ (Payload.valid labels s (Facts.pt w b) x)) :
    Proof Δ (TreeCheck.ok labels s (Row.bankTree w b x)) :=
  TreeCheck.number (TreeCheck.leaf (by decide)
    (Facts.rowAt (a := .var 0) (Encode.tag 0 Encode.zero) (underNumber (w := w) (i := b) h)))

def downTree (a : Term n) (h : Proof Δ (Payload.valid labels s (Facts.pt w b) x)) :
    Proof Δ (TreeCheck.ok labels s (Row.downTree w b a x)) :=
  TreeCheck.number (TreeCheck.combine
    (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
    (TreeCheck.leaf (by decide)
      (Facts.rowAt (a := .var 0) (Encode.tag 0 Encode.zero) (underNumber (w := w) (i := b) h))))

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.state N p s log stack trees ctx xs cs))
    (sound : Proof Δ (Deep.state log trees ctx xs cs))
    (book : Proof Δ (state labels s log trees ctx xs cs))
include old guard sound book

def bankMember (target : Proof Δ (mem ctx (tagTerm 4 a))) (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (Row.atZero b))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm 11 (Row.atZero b))
      (.unary (rowValue false) x) (Row.bankTree w b x)) := by
  have top := Facts.lookupBank old (State.active book) target
  have h := Member.bankRead (Proof.conjRight top) (Facts.lookupMember old (State.active book) hit)
  exact .conjIntro (Guard.bankMember old guard hit (.conjLeft h) denied)
    (.conjIntro (Deep.bankMember old sound _ denied)
      (State.invoke book old (.conjLeft guard) denied (Row.bankValid _) (bankTree h)))

/-- Both the list tag and the strict arithmetic premise follow from the
two actual context entries, even when their certificates have different owners. -/
def rowDown {c : Num} (target : Proof Δ (mem ctx (joinCode 5 (val (num c)) a)))
    (hit : Proof Δ (mem ctx (joinCode 1 b a)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))))) :
    let x := Exit.get ctx xs (joinCode 1 b a)
    Proof Δ (together labels N p s log stack trees ctx ann refs cs
      (tagTerm 11 (joinCode 9 (Row.below (val (num c))) (Row.atZero b)))
      (.unary (rowValue true) x) (Row.downTree w b (val (num c)) x)) := by
  have top := Facts.lookupRow (c := c) old (State.active book) target
  have h := Member.rowRead (Subject.tag top) (Facts.lookupMember old (State.active book) hit)
  exact .conjIntro (Guard.rowDown old guard hit (.conjLeft (.conjLeft h)) denied)
    (.conjIntro (Deep.rowDown (c := c) old sound (.conjRight h) denied)
      (State.invoke book old (.conjLeft guard) denied (Row.downValid _) (downTree _ (.conjLeft h))))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
