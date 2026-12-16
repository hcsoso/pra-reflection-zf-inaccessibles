import TimeTravelZF.LinkVaultDynamicEquality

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

def at17 (A B : Nat) (h : Reach (startAt idx) path ⟨.commonRoof A B,o,m,Γ⟩)
    (ok : (Tree.commonRoof A B).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := numeralEquation (Δ := test :: Δ) Encode.args A
  have eb := numeralEquation (Δ := test :: Δ) Encode.args B
  have shape := Encode.cell 0 (Encode.tag 17 (Encode.join ea eb)) same Encode.zero Encode.zero
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have pathEq (k : Nat) : Builds (test :: Δ) (form (.prec (k+1) 0)) (Multi.path (.numeral k)) :=
    Encode.tag 2 (Encode.join ((numeralEquation Encode.args (k+1)).eqTrans (numeralSum k 1).symmEq) Encode.zero)
  have mark := Encode.tag 9 (Encode.join (Encode.tag 3 Encode.zero) (Encode.tag 9 (Encode.join (pathEq A) (pathEq B))))
  have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 mark)))
  exact .impIntro (step (Dynamic.common active hit))

def at21 (h : Reach (startAt idx) path ⟨.bankExists,o,m,Γ⟩)
    (ok : (Tree.bankExists).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have shape := Encode.cell 0 (Encode.tag 21 Encode.zero) same Encode.zero Encode.zero
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 (Encode.tag 4 Encode.zero))))
  exact .impIntro (step (Dynamic.bankStep active hit))
end Dynamic.Dispatch
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
