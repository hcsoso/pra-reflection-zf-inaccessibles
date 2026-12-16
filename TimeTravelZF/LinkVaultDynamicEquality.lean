import TimeTravelZF.LinkVaultDynamicEdges

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic.Dispatch
open Frozen
variable {zs shelf : Term n} {driver : Program 4} {R : Formula n}
open Library Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
variable (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
  (step : Next Δ driver p i R)
include old step

def at14 (A : Nat) (h : Reach (startAt idx) path ⟨.refl A,o,m,Γ⟩)
    (ok : (Tree.refl A).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := numeralEquation (Δ := test :: Δ) Encode.args A
  have shape := Encode.cell 0 (Encode.tag 14 ea) same Encode.zero Encode.zero
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 0 (Encode.join ea ea))))
  exact .impIntro (step (Dynamic.graph active (q := 0) (by decide) (by decide) (by decide)
    (send14 (.numeral A) ctx w xs) hit))

def at15 (A B C : Nat) (h : Reach (startAt idx) path ⟨.eqContainer A B C,o,m,Γ⟩)
    (ok : (Tree.eqContainer A B C).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := numeralEquation (Δ := test :: Δ) Encode.args A
  have eb := numeralEquation (Δ := test :: Δ) Encode.args B
  have ec := numeralEquation (Δ := test :: Δ) Encode.args C
  have shape := Encode.cell 0 (Encode.tag 15 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ec ea))))
  exact .impIntro (step (Dynamic.graph active (q := 1) (by decide) (by decide) (by decide)
    (send15 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit))

def at16 (A B C : Nat) (h : Reach (startAt idx) path ⟨.eqCoord A B C,o,m,Γ⟩)
    (ok : (Tree.eqCoord A B C).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := numeralEquation (Δ := test :: Δ) Encode.args A
  have eb := numeralEquation (Δ := test :: Δ) Encode.args B
  have ec := numeralEquation (Δ := test :: Δ) Encode.args C
  have shape := Encode.cell 0 (Encode.tag 16 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 0 (Encode.join eb ec))))
  exact .impIntro (step (Dynamic.graph active (q := 0) (by decide) (by decide) (by decide)
    (send16 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit))
end Dynamic.Dispatch
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
