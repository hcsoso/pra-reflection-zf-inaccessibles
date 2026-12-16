import TimeTravelZF.TripAgreementProofTreeDepthSmaller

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

def carryLaw : Law where
  claim t d k := .imp (Env.live d t) (Env.live (plus k d) (shift t k))
  free _ _ _ := .imp (.eq _ _) (.eq _ _)
  subst := by
    intros
    simp only [Env.live,Env.peak,Internal.lower,shift,plus,Formula.subst,Term.subst_binary,
      Term.subst_zero,Term.subst_unary]

def carryRules : carryLaw.Rules where
  nil := by
    intro m Γ d k
    refine .impIntro (Env.liveMap (shiftNil k) ?_)
    have h := Grid.offset k (branchAssumption (Δ := Γ) (Env.live d .zero))
    exact extendBound h (incBound (fitOfGap (addComm _ _)))
  cons := by
    intro m Γ x t d k ih
    have h := branchAssumption (Δ := Γ) (Env.live d (push x t))
    have front := extendBound h (incBound (Env.headBound _ _))
    have rest := extendBound h (incBound (Env.tailBound _ _))
    exact .impIntro (Env.liveMap (shiftCons _ _ _)
      (Env.extend (Grid.offset k front) (.impElim (PRA.under _ ih) rest)))

def carry (k : Term n) (ok : Proof Δ (Env.live d t)) :
    Proof Δ (Env.live (plus k d) (shift t k)) :=
  .impElim (carryLaw.prove carryRules t d k) ok

def slots (d x : Term n) := Formula.conj (.eq x (tagTerm 1 (tl x))) (Env.live d (tl x))

def certify (ok : Proof Δ (Env.live d t)) : Proof Δ (slots d (tagTerm 1 t)) :=
  .conjIntro (mapTwo .nodeCode (.refl _) (tailEq _ _).symmEq) (Env.liveMap (tailEq _ _) ok)

def changeSlots (e : Proof Δ (.eq x y)) (ok : Proof Δ (slots d x)) : Proof Δ (slots d y) := by
  have tails := mapOne .rightCode (mapOne .pred e)
  exact .conjIntro (e.symmEq.eqTrans ((Proof.conjLeft ok).eqTrans (mapTwo .nodeCode (.refl _) tails)))
    (Env.liveMap tails.symmEq (.conjRight ok))

def send (k : Term n) (ok : Proof Δ (slots d x)) :
    Proof Δ (slots (plus k d) (.binary sendCode x k)) :=
  changeSlots ((mapTwo sendCode (.conjLeft ok) (.refl k)).eqTrans (Multi.sendRow _ _)).symmEq
    (certify (carry k (.conjRight ok)))

def paste (a b u v j z : Term n) (ok : Proof Δ (slots (count s) x)) :
    Proof Δ (slots (count (result s a b u v j z)) (.binary sendCode x (width u))) := by
  have moved := send (width u) ok
  exact .conjIntro (.conjLeft moved) (replaceBound (countTrip _ _ _ _ _ _ _).symmEq (.refl _)
    (.conjRight moved))

def draw (N a k : Term n) (ok : Proof Δ (slots (count s) x)) :
    Proof Δ (slots (count (output N s a k)) x) :=
  .conjIntro (.conjLeft ok) (outputBase N a k (.conjRight ok))

def restore (s a b v j z : Term n) (ok : Proof Δ (slots (width u) x)) :
    Proof Δ (slots (count (result s a b u v j z)) x) :=
  .conjIntro (.conjLeft ok) (Env.enlarge (.conjRight ok) (fitOfGap (countTrip _ _ _ _ _ _ _).symmEq))

def readSlots (ok : Proof Δ (slots d x)) : Proof Δ (slots d (chain x)) :=
  certify (tailLive (.conjRight ok))

def smallerSlots (k : Term n) (ok : Proof Δ (slots d x)) :
    Proof Δ (.conj (slots d (tagTerm 1 (retained k x))) (slots d (tagTerm 1 (suffix k x)))) :=
  .conjIntro (certify (retainedLive k (.conjRight ok))) (certify (suffixLive k (.conjRight ok)))
end Row
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
