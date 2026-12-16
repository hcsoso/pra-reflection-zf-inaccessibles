import TimeTravelZF.LinkVaultLift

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

/-- Some exits issue draws before returning to the saved continuation.
The physical tape and both lists of saved data must reflect these draws. -/
def State.receiveAfter (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (pages : Proof Δ (Ledger.valid ((source driver).budget p) p out book))
    (saved : Proof Δ (Vault.valid ((source driver).budget p) p out log vault))
    (hit : Proof Δ (pointsTo log (size log) f t r))
    (ready : Funding.Ready Δ driver p (.unary .succ i) (tripMoves past t) (returnsTo out t)
      (Annotation.left t) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (push arg (Annotation.deps t)))
    (head : Proof Δ (Cert.valid (world ((source driver).budget p) p (returnsTo out t))
      (scope log) (sourceF r) arg c)) :
    State Δ driver p (.unary .succ i) (tripMoves past t) (returnsTo out t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (push arg (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have info := History.fetch run.history hit
  have frozen := Ledger.get pages (Proof.conjLeft info)
  have data := Cert.read head
  have rows := Inputs.extend (Archive.recover (keyData t) (markData t) (Annotation.pivot t)
    (origin t) (markDot t) frozen) (Proof.conjLeft data)
  have links := Inputs.extend (Proof.conjRight info) (Proof.conjLeft (Proof.conjRight data))
  exact ⟨⟨⟨⟨⟨⟨ready,rows⟩,Ledger.trip _ _ _ _ _ _ pages⟩,run.history,links⟩,
    old.live.state.sites,Sites.fetch old.live.state.sites hit⟩,
    addHead (fetch saved hit) head⟩,trip _ _ _ _ _ _ saved⟩


def atomTree (f x : Term n) := node (Cert.header f x .zero .zero) .zero .zero

def atomicInput (s log x : Term n) {q : Nat} (tag : Proof Δ (.eq (hd f) (.numeral q)))
    (a8 : q ≠ 8) (a9 : q ≠ 9) (a10 : q ≠ 10) (a11 : q ≠ 11) :
    Proof Δ (Cert.valid s (scope log) f x (atomTree f x)) := by
  have miss : ∀ j : Nat, q ≠ j → Proof Δ (Formula.eq (hd f) (.numeral j)).neg := by
    intro j neq
    exact .impIntro (.impElim (Anchor.distinct q j neq)
      ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  have no : Proof Δ (Formula.eq f (neg (tl f))).neg := by
    refine .impIntro (.impElim (PRA.under _ (miss 8 a8)) ?_)
    exact (mapOne .leftCode (mapOne .pred assumeEq)).eqTrans (headEq _ _)
  have link : Proof Δ (row Links.test (scope log) f .zero .zero) :=
    Links.encode (.impIntro (.absurd (.impElim (PRA.under _ (miss 8 a8)) assumeEq)))
  exact Cert.leaf (Archive.other s x .zero no) link (.conjIntro (miss 9 a9) (.conjIntro (miss 10 a10) (miss 11 a11)))

def bankTree (r m j : Term n) :=
  envelope (sourceF r) (sent j (Multi.bankArg m))
    (atomTree (tl (sourceF r)) (Multi.bankValue m (.unary .succ j)))

def certifyBank (s m j : Term n) (hit : Proof Δ (pointsTo log (size log) Fresh.banks t r)) :
    Proof Δ (Cert.valid s (scope log) (sourceF r) (sent j (Multi.bankArg m)) (bankTree r m j)) := by
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have child := Signature.unbind (Links.join same (formulaEq (receiverShape hit)))
  have inner := (Proof.conjLeft (weak child)).symmEq.eqTrans (headEq _ _)
  exact sealInstance tag (Multi.sendBank _ _) (atomicInput _ _ _ (q := 4) inner
    (by decide) (by decide) (by decide) (by decide))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
