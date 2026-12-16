import TimeTravelZF.LinkVaultBookSteps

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
variable {driver : Program 4}

def State.quotedUnpack (old : State Δ driver p i g s (unaryCell 3 d ctx l) ctx pc w xs a book log refs kids vault)
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Library.rule l (push (fst d) (push (snd d) ctx)))) :
    let c := pick ctx kids (tagTerm 9 d)
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault := by
  let run := old.live.state.run
  have opened : Opened Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l (push (fst d) (push (snd d) ctx))
      pc w (projected ctx xs d) book log :=
    ⟨Links.physical run.state.checked.state,child,Ledger.draw (index s g) .one run.state.pages,
      run.history,old.live.state.sites⟩
  have drawn := drawList (index s g) .zero old.live.certs
  have pairOk := Proof.conjRight (Cert.split (Cert.lookup drawn hit))
  have L := Cert.read (Proof.conjLeft pairOk)
  have B := Cert.read (Proof.conjRight pairOk)
  have data := Annotation.draw (index s g) .zero run.state.checked.inputs
  have more := Inputs.extend (Inputs.extend data (Proof.conjLeft B)) (Proof.conjLeft L)
  have links := Inputs.extend (Inputs.extend run.active
    (Proof.conjLeft (Proof.conjRight B))) (Proof.conjLeft (Proof.conjRight L))
  exact ⟨⟨opened.finish more links,openList drawn hit⟩,draw (index s g) .one old.saved⟩

open Library Library.Encode Source.Quote
variable {R : Formula n} {idx o m : Nat} {path : List Bool} {Γ : Ctx}
variable (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
  (step : Next Δ driver p i R)
include old step

def atUnpack (A B : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Tree.unpack A B u).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have eb := Encode.ident (Δ := test :: Δ) (form B)
  have key := Encode.join ea eb
  have shape := Encode.one 3 key same (Encode.ident (addr u (A :: B :: Γ)))
  have active := (old.extend test).rewrite (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have child := Encode.accept (Δ := test :: Δ) lt (h.append (.unpack .here))
  have left := (ea.eqTrans (pairFields.left (val (form A)) (val (form B))).symmEq)
  have right := (eb.eqTrans (pairFields.right (val (form A)) (val (form B))).symmEq)
  exact .impIntro (step (active.quotedUnpack hit
    (transport (.refl _) (cons left (cons right same)).symmEq child)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
