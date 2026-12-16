import TimeTravelZF.TripAgreementProofTreeDepthLookup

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

def program := eitherP legacy (lookup catalogue)
def admits (x d : Term n) := Formula.eq (.ternary program x d .zero) .one
def ready (x g w : Term n) :=
  Formula.conj (.eq (TreeScan.ctx x) g) (admits x (size (Env.obj w)))

def ordinary (w : Term n) (h : Proof Δ (provesAt Replace.scanner x g)) :
    Proof Δ (ready x g w) := by
  have b := recover h
  exact .conjIntro (.conjLeft b) ((branchEq legacy (lookup catalogue) _ _ _).eqTrans
    (firstChoice _ ((legacyEq _ _ _).eqTrans (.conjRight b))))

def atKey {e : Key} (mem : e ∈ catalogue) (addr : Proof Δ (.eq x (Library.address e)))
    (same : Proof Δ (.eq (TreeScan.ctx x) g))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral (site e).objs))) :
    Proof Δ (ready x g w) :=
  .conjIntro same ((branchEq legacy (lookup catalogue) _ _ _).eqTrans
    (secondChoice _ (accept catalogue e .zero mem (.conjIntro addr bound))))

def atPath {j : Nat} {path : List Bool} {z : Library.Site}
    (lt : j < 13) (edge : Reach (startAt j) path z)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral z.objs))) :
    Proof Δ (ready (Encode.code z) (Encode.val (Encode.env z.gamma)) w) := by
  refine atKey ((listed j path).mpr ⟨lt,edge.mem⟩) (Encode.exactAddress edge).symmEq
    (Stock.addressContext _ _ _ _) ?_
  change Proof Δ (Internal.lower _ (.numeral (path.foldl Library.advance (startAt j)).objs))
  rw [edge.read]
  exact bound

def change (ex : Proof Δ (.eq x y)) (eg : Proof Δ (.eq g h)) (ew : Proof Δ (.eq (Env.obj w) (Env.obj v)))
    (ok : Proof Δ (ready x g w)) : Proof Δ (ready y h v) :=
  .conjIntro ((ctxMap ex).symmEq.eqTrans ((Proof.conjLeft ok).eqTrans eg))
    ((mapThree program ex.symmEq (mapOne Lists.size ew.symmEq) (.refl _)).eqTrans (.conjRight ok))

def branch (x g w : Term n) (e : Key) :=
  Formula.conj (fits x (size (Env.obj w)) e) (.eq (TreeScan.ctx x) g)

def dispatch (h : Proof Δ (ready x g w))
    (normal : Proof Δ (.imp (provesAt Replace.scanner x g) R))
    (quote : ∀ e ∈ catalogue, Proof Δ (.imp (branch x g w e) R)) : Proof Δ R := by
  refine chooseCases ((branchEq legacy (lookup catalogue) x (size (Env.obj w)) .zero).symmEq.eqTrans
    (.conjRight h)) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ normal) (enter
      ((legacyEq _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (.conjLeft h))))
  · refine .impIntro (eliminate (x := x) (d := size (Env.obj w)) (g := .zero) catalogue assumeEq ?_)
    intro e mem
    exact .impIntro (.impElim (PRA.under _ (PRA.under _ (quote e mem)))
      (.conjIntro (.logical (.premise .zero)) (PRA.under _ (PRA.under _ (.conjLeft h)))))

def checked (h : Proof Δ (ready x g w))
    (normal : Proof Δ (.imp (provesAt Replace.scanner x g) R))
    (quote : ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site, Reach (startAt j) path z → z.Valid →
      Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
        (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) g)) R)) :
    Proof Δ R := by
  refine dispatch h normal ?_
  rintro ⟨j,path⟩ mem
  have good := readValid mem
  exact quote j path ((listed j path).mp mem).1 _ good.1 good.2

def forget (h : Proof Δ (ready x g w)) : Proof Δ (provesAt Library.rule x g) := by
  refine dispatch h (.impIntro (Library.promote (.logical (.premise .zero)))) ?_
  intro e mem
  have test := branchAssumption (Δ := Δ) (branch x g w e)
  have eq := Proof.conjLeft (Proof.conjLeft test)
  have addr := eq.eqTrans (Encode.exactAddress (readValid mem).1)
  exact .impIntro (Library.quoted e mem eq (liveEq addr.symmEq (Encode.liveRaw _ _)) (.conjRight test))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
