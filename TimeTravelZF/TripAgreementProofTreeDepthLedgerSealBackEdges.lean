import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackTerminals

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

namespace Ordinary
open Separate
def leafChange {j : Nat} (eq : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Leaf.cell j a ctx) (Leaf.cell j b ctx)) :=
  mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) eq) (.refl _))) (.refl _)

variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (resume : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver gate p i R)
  (special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver gate p i R)
include clr old check resume special

def applyEdge :
    Proof Δ (.imp (enabled (Leaf.rule 11 Leaf.edgeKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 11 Leaf.edgeKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let b := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) b) := .refl _
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have pos := memberBridge (memTransport (.refl _) (Leaf.tag 1 l r).symmEq (.conjLeft keys))
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 (Leaf.tag 2 l r)).symmEq
    (.conjLeft (.conjRight keys)))
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 11 z ctx))).eqTrans
    (leafChange (PairRange.allPairs z).symmEq)
  have st := old.weaken F
  have hh := PRA.under F check
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  exact .impIntro (Full.dispatch (PRA.under F clr)
    ((st.change shape).graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send11 a b ctx w xs) hit)
    (Full.pathReturn st.data hh (Physical.edge st.data (Physical.State.active P) pos) hit)
    resume special)

def applyTrans :
    Proof Δ (.imp (enabled (Leaf.rule 10 Leaf.transKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 10 Leaf.transKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let t := Term.unary .rightCode z
  let b := Term.unary .leftCode t
  let c := Term.unary .rightCode t
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) t) := .refl _
  have u := unaryComp .leftCode _ ys r
  have v := unaryComp .rightCode _ ys r
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have left := memberBridge (memTransport (.refl _) (Leaf.tag 2 l u).symmEq (.conjLeft keys))
  have right := memberBridge (memTransport (.refl _) (Leaf.tag 2 u v).symmEq (.conjLeft (.conjRight keys)))
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 (Leaf.tag 2 l v)).symmEq
    (.conjLeft (.conjRight (.conjRight keys))))
  have pair := (PairRange.allPairs (Δ := F :: Δ) z).symmEq.eqTrans
    (mapTwo .pairCode (.refl a) (PairRange.allPairs t).symmEq)
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 10 z ctx))).eqTrans
    (leafChange pair)
  have st := old.weaken F
  have hh := PRA.under F check
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  exact .impIntro (Full.dispatch (PRA.under F clr)
    ((st.change shape).graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send10 a b c ctx w xs) hit)
    (Full.pathReturn st.data hh (Physical.trans st.data (Physical.State.active P)
      (Physical.State.board P) left right) hit) resume special)

def applyRoof :
    Proof Δ (.imp (enabled (Leaf.rule 17 Leaf.roofKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 17 Leaf.roofKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let b := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) b) := .refl _
  have zero := numeralEquation (Δ := F :: Δ) ys 0
  have path {u : Program 1} {v : Term n} (eq : Proof (F :: Δ) (.eq (.app u ys) v)) :
      Proof (F :: Δ) (.eq (.app (Leaf.rel 2 (succ.apply₁ u) (constNat 1 0)) ys) (Multi.path v)) :=
    Leaf.tag 2 ((unaryComp .succ _ ys eq).eqTrans
      ((addSucc v .zero).eqTrans (mapOne .succ (addZero _))).symmEq) zero
  have mark := fixedEq 8 (fixedEq 10 (Leaf.tag 9 (fixedEq 3 zero)
    (Leaf.tag 9 (path l) (path r))))
  have info := Leaf.elim en
  have hit := memberBridge (memTransport (.refl _) mark.symmEq (.conjLeft (.conjRight info)))
  have shape := (.conjLeft info : Proof (F :: Δ) (.eq x (Leaf.cell 17 z ctx))).eqTrans
    (leafChange (PairRange.allPairs z).symmEq)
  have st := old.weaken F
  exact .impIntro (Full.dispatch (PRA.under F clr) ((st.change shape).common hit)
    (Full.common st.data (PRA.under F check) st.live g hit) resume special)

def applyFreshLeaf :
    Proof Δ (.imp (enabled Fresh.leafRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.leafRule Replace.scanner x ctx
  have info := Fresh.leafElim (branchAssumption (Δ := Δ) F)
  have context := Proof.conjRight info
  have hit := memberBridge (memTransport context (.refl _) (presentHead _ _))
  have shape : Proof (F :: Δ) (.eq x (Funding.terminal 21 .zero ctx)) :=
    (Proof.conjLeft info).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) context.symmEq)) (.refl _))
  have st := old.weaken F
  exact .impIntro (Full.dispatch (PRA.under F clr) ((st.change shape).bank hit)
    (Full.newBank st.data (PRA.under F check) g hit) resume special)

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
