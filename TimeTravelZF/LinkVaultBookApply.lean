import TimeTravelZF.LinkVaultBookInstance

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
open Library Library.Encode Source.Quote
variable {driver : Program 4} {R : Formula n} {idx o m : Nat} {path : List Bool} {Γ : Ctx}
variable (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
  (step : Next Δ driver p i R)
include old step

def atObjectInstance (A : F) (b : Nat) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceAt A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceAt A b u,o,m,Γ⟩) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨_,negative⟩,_⟩⟩ := ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have eb := Encode.ident (Δ := test :: Δ) (form (A.inst b))
  have key := Encode.join ea (Encode.ident (lit b))
  have child := tip eb (cons (Encode.tag 8 eb) same)
  have shape := Encode.one 7 key same child
  have active := (old.extend test).rewrite (eq.eqTrans shape)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 10 ea)))
  let y := val (n := n) (form (A.inst b))
  have prem : Proof (test :: Δ) (.eq (Exit.premise (clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  have sig := Signature.reverse (Signature.objects (Δ := test :: Δ) A (ZF.push b id))
  exact .impIntro (step (active.quoteInstance no hit (Links.join (formulaEq prem) sig)).2.2)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
