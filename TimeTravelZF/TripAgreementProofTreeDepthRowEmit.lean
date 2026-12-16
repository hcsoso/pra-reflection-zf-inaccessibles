import TimeTravelZF.TripAgreementProofTreeDepthRows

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

open Cert.Vault (fieldsAt supplies graphRead)
namespace Row

def send22 (a b ctx w xs : Term n) :
    Proof Δ (supplies rowArgs 22 (pair a b) ctx w xs (tagTerm 11 (atZero b))
      (.unary (rowValue false) (Exit.get ctx xs (joinCode 1 b a)))) := by
  let ys := fieldsAt 22 (pair a b) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 22 (pair a b))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have x := firstField data
  have y := secondField data
  exact takeLt 22 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
      (fixedEq 8 (fixedEq 11 (fixedEq 5 (binaryComp .pairCode _ _ ys
        (fixedEq 0 (numeralEquation ys 0)) y)))))
    (unaryComp (rowValue false) _ ys (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
      (fixedEq 1 (binaryComp .pairCode _ _ ys y x)))))

def send24 (a b c ctx w xs : Term n) :
    Proof Δ (supplies rowArgs 24 (pair a (pair b c)) ctx w xs
      (tagTerm 11 (joinCode 9 (below c) (atZero b)))
      (.unary (rowValue true) (Exit.get ctx xs (joinCode 1 b a)))) := by
  let ys := fieldsAt 24 (pair a (pair b c)) ctx w xs
  have op : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 24 (pair a (pair b c)))) := .equation (.proj 0 ys)
  have tag := (firstEq op).eqTrans (headEq _ _)
  have data := (moreEq op).eqTrans (tailEq _ _)
  have x := firstField data
  have y := firstField (secondField data)
  have t := secondField (secondField data)
  have z := fixedEq 0 (numeralEquation (Δ := Δ) ys 0)
  have test := fixedEq 7 (binaryComp .pairCode _ _ ys z (unaryComp liftNumber _ ys t))
  have row := fixedEq 5 (binaryComp .pairCode _ _ ys z y)
  exact skipLt 23 1 _ tag (takeLt 24 _ tag (binaryComp .pairCode _ _ ys
    (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
      (fixedEq 8 (fixedEq 11 (fixedEq 9 (binaryComp .pairCode _ _ ys test row)))))
    (unaryComp (rowValue true) _ ys (graphRead (.equation (.proj 1 ys)) (.equation (.proj 2 ys))
      (fixedEq 1 (binaryComp .pairCode _ _ ys y x))))))

def dispatch {op : Nat} (N p g s pc w xs ctx d : Term n)
    (ok : op = 22 ∨ op = 24 ∨ op = 25) :
    let ys := Multi.pr N p g s (Multi.leaf op d ctx pc w xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (leafCode rowArgs) ys)) := by
  have h := Multi.route (Δ := Δ) N p g s .zero op d ctx .zero .zero pc w xs
  by_cases e : op = 22
  · subst op
    exact takeSucc _ _ _ _ (Proof.impElim (zeroCases _) h.head)
      (skipLt 10 12 _ h.op (skipLt 17 5 _ h.op (skipLt 22 0 _ h.op (takeLt 22 _ h.op (.refl _)))))
  by_cases d24 : op = 24
  · subst op
    exact takeSucc _ _ _ _ (Proof.impElim (zeroCases _) h.head)
      (skipLt 10 14 _ h.op (skipLt 17 7 _ h.op (skipLt 22 2 _ h.op
        (skipLt 23 1 _ h.op (skipLt 24 0 _ h.op (underLimit 26 (by decide) _ h.op (.refl _)))))))
  · have e25 : op = 25 := by omega
    subst op
    exact takeSucc _ _ _ _ (Proof.impElim (zeroCases _) h.head)
      (skipLt 10 15 _ h.op (skipLt 17 8 _ h.op (skipLt 22 3 _ h.op
        (skipLt 23 2 _ h.op (skipLt 24 1 _ h.op (takeLt 25 _ h.op (.refl _)))))))
end Row

def Running.direct {op : Nat} {arg : Term n} {code : Program 3}
    (old : Running Δ driver gate p i g s (Funding.terminal op b ctx) ctx pc w xs
      log stack trees ann refs ms cs)
    (route : let ys := Multi.pr ((source driver).budget p) (tableAt p) g s (Multi.leaf op b ctx pc w xs)
      Proof Δ (.eq (.app Numeric.execute ys) (.app (leafCode code) ys)))
    (req : Proof Δ (supplies code op b ctx w xs f arg))
    (negative : Proof Δ (mem ctx (neg f)))
    (ok : Proof Δ (Context.usable ((source driver).budget p) p s log w f arg c)) :
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs f arg c := by
  have path := Store.route (Proof.conjLeft old.sites) old.data negative
  have ret := Denials.useLive path.ret
  have cmd := Cert.Vault.directEmit (p := p) (g := g) (pc := pc) route req path.sel ret
  have tape := old.run.site.sync
  have play := Multi.empty (Proof.conjLeft (Proof.conjRight tape.state))
  have run := Cert.Vault.Special.resume path.jump
    (Multi.sync tape cmd (play.trip ret.guards) (Multi.nonempty _ _))
  exact old.arrive negative (Store.land old.data negative path run (Store.invoke old.data negative ok))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
