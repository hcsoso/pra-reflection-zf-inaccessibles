import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanArchive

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
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

namespace Pages
open Support.Check.Origin (label nextSize)
variable {ps : Term n}
variable (ok : Proof Δ (pages labels tape N p s log))
include ok

def append (a : Term n) : Proof Δ (pages labels tape N p s (snoc log a)) :=
  .conjIntro (.conjLeft ok) (.conjIntro (.conjLeft (.conjRight ok))
    (.conjIntro (board ok) (.conjIntro (lengths ok)
      (.conjIntro (boundTo ok) (Records.append _ (records ok))))))

def draw (a k : Term n) (E : Extends labels next) (E' : Extends (rise labels) (rise next))
    (len : Proof Δ (.eq (size next) (Support.clock (output N s a k)))) :
    Proof Δ (pages next (Support.Check.Origin.next tape k) N p (output N s a k) log) :=
  .conjIntro len (.conjIntro (nextSize _ _ _ (.conjLeft (.conjRight ok)))
    (.conjIntro (Color.Checked.draw _ _ _ (board ok))
      (.conjIntro (WidthCheck.draw _ _ _ (lengths ok)) (.conjIntro (Match.advance _ E (boundTo ok))
        (Records.advance _ _ E' (.conjLeft ok) (board ok) (records ok))))))

def plain (a k : Term n) :
    Proof Δ (pages (Support.Check.Origin.next labels k) (Support.Check.Origin.next tape k)
      N p (output N s a k) log) :=
  draw ok _ _ (blankDraw _ _) (blankRise _ _) (nextSize _ _ _ (.conjLeft ok))

def issue (g : Term n) (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (key : Proof Δ (Travel.slot (dots s) j (Support.point N j k .zero)))
    (hit : Proof Δ (Travel.slot labels k (label c ps)))
    (edge : Proof Δ (boundedEdge s i j)) (early : Proof Δ (Env.live j ps))
    (formula : Proof Δ (.eq f (insMatrix c)))
    (obj : Proof Δ (.eq (Env.obj w) (push i (push j ps)))) (nums : Proof Δ (.eq (Env.nums w) .zero))
    (arg : Proof Δ (TriggerDraw.verified labels N p s log w f x b))
    (checked : Proof Δ (Tree.ok labels tape (size tape) s b)) :
    Proof Δ (pages (Support.Check.Origin.next labels (.numeral 2))
      (Records.newTape tape N s g i j w f x b) N p (Exit.dst N s g) log) := by
  have sync := Proof.conjLeft (Proof.conjRight ok)
  exact .conjIntro (nextSize _ _ _ (.conjLeft ok))
    (.conjIntro (writeSize N (Anchor.index s g) _ _ _ _ sync)
      (.conjIntro (Color.Checked.draw _ _ _ (board ok))
        (.conjIntro (WidthCheck.draw _ _ _ (lengths ok))
          (.conjIntro (Match.issue g x b (boundTo ok) key hit edge early formula obj nums)
            (Records.writeValid g i j sync book (records ok) arg checked)))))

end Pages
end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
