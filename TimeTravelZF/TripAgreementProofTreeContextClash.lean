import TimeTravelZF.TripAgreementProofTreeContextTest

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
namespace Context
open Cert (sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt images)
open Annotation (origin)
variable {ctx xs cs : Term n}

open Exit (neg)
open Inputs (pick)

def empty (N p s log y : Term n) :
    Proof Δ (checks N p s log y .zero .zero .zero) := Inputs.initial _ _

def keep (old : Proof Δ (checks N p s log y ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (checks N p s log y g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def add (old : Proof Δ (checks N p s log y ctx xs cs))
    (head : Proof Δ (usable N p s log y f x c)) :
    Proof Δ (checks N p s log y (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old (give head)

def select (old : Proof Δ (checks N p s log y ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (usable N p s log y f (pick ctx xs f) (pick ctx cs f)) :=
  take (.conjRight (.conjRight (Inputs.select old hit)))

def reframe (e : Proof Δ (equalEnv w y)) (old : Proof Δ (checks N p s log y ctx xs cs)) :
    Proof Δ (checks N p s log w ctx xs cs) := by
  refine Inputs.build (.conjLeft old) (.conjLeft (.conjRight old)) (.impIntro ?_)
  exact give (changeEnv (PRA.under _ e) (take (Inputs.atRow (PRA.under _ old) assumeEq)))

def selected (ctx cs f : Term n) := pointer (pick ctx cs (neg f))
def answer (ctx cs f : Term n) :=
  Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) (pick ctx cs f)

def atClash (old : Proof Δ (checks N p s log y ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let z := selected ctx cs f
    let t := noteAt z
    Proof Δ (usable N p (Mixed.boardFor s t) log (resume t) (sourceF (refAt z))
      (sent (origin t) (pick ctx xs f)) (answer ctx cs f)) :=
  applyAt (select old denied) (select old hit)

/-- Once the saved tail is valid on the restored board, its frame
change and the new argument are both determined by the selected denial. -/
def resumePage (old : Proof Δ (checks N p s log y ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f))
    (saved : let z := selected ctx cs f
             let t := noteAt z
             Proof Δ (checks N p (Mixed.boardFor s t) log (Annotation.frame t)
               (Links.context (refAt z)) (Annotation.deps t) l)) :
    let z := selected ctx cs f
    let t := noteAt z
    let r := refAt z
    Proof Δ (checks N p (Mixed.boardFor s t) log (resume t)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push (answer ctx cs f) l)) :=
  add (reframe (branchEnv _ _) saved) (atClash old denied hit)
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
