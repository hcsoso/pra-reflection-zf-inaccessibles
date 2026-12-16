import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumCredit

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

namespace Minimum.Build

/-- The gate need only accept the rows issued by this rule. The proof is
uniform in the index since the number of rows depends on a term value. -/
def Accepts (gate : Program 1) (A : F) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (N b d w j log ann refs : Term m),
    Proof Γ (.eq (.unary gate (Mixed.item (size log) (question A) (originAt N b j)
      (Birth.fresh N (layer N b j)) .zero .zero (savedFrame j w) (pageAt N b j)
      (contextAt A j) (stackAt d (count b) w j) ann refs)) .one)

def destinations (gate : Program 1) (log : Term n) :=
  Formula.conj (Depth.sites gate log) (origins log)

def moveDestinations (e : Proof Δ (.eq log l)) (h : Proof Δ (destinations gate l)) :
    Proof Δ (destinations gate log) :=
  .conjIntro (.conjIntro (moveEntries e (.refl _) (.conjLeft (.conjLeft h)))
    (moveEntries e (.refl _) (.conjRight (.conjLeft h)))) (moveEntries e (.refl _) (.conjRight h))

def issueDestination (A : F) (ok : Accepts gate A)
    (paid : Proof Δ (Internal.lower N (required (question A))))
    (h : Proof Δ (destinations (funded gate) (book z)))
    (e : Proof Δ (.eq t (update A j z N b d w))) :
    Proof Δ (destinations (funded gate) (book t)) := by
  have live : Proof Δ (nonzeroTerm (fst (savedFrame j w))) :=
    liveEq (Annotation.head (Proof.refl (savedFrame j w))).symmEq (.succNotZero .one)
  have test := ok (Γ := Δ) N b d w j (book z) (notes z) (links z)
  have creditAt := replaceBound (Birth.freshCredit N (layer N b j)).symmEq (Proof.refl _) paid
  have decision := (fundingTest gate (size (book z)) (question A) (originAt N b j)
    (Birth.fresh N (layer N b j)) .zero .zero (savedFrame j w) (pageAt N b j)
    (contextAt A j) (stackAt d (count b) w j) (notes z) (links z)).intro creditAt test
  have safe := Depth.special (Proof.conjLeft h) (.conjIntro live decision)
  exact moveDestinations (Annotation.head (Annotation.head e))
    (.conjIntro safe (originsSpecial _ _ _ _ _ _ _ _ _ _ (.conjRight h)))

def destinationFamily (A : F) (ok : Accepts gate A) : Family A where
  holds := fun N _ _ _ _ _ _ z _ => Formula.conj (Internal.lower N (required (question A)))
    (destinations (funded gate) (book z))
  free := by
    intros
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  subst := by
    intros
    simp only [Internal.lower,required,question,tagTerm,val,Term.numeral,destinations,Depth.sites,Mixed.sites,archive,origins,Entries.allAt,
      Inputs.passes,Inputs.bad,book,fst,size,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  grow := fun _ _ h _ e => .conjIntro (.conjLeft h) (issueDestination A ok (.conjLeft h) (.conjRight h) e)

def keepDestinations (A : F) (x k : Term n) (ok : Accepts gate A)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (safe : Proof Δ (Depth.sites (funded gate) log)) (past : Proof Δ (origins log))
    (denied : Proof Δ (mem ctx (neg (goal A)))) :
    let d := pick ctx xs (neg (goal A))
    let c := pick ctx cs (neg (goal A))
    let z := generation A N s x k d w c log stack trees
    Proof Δ (destinations (funded gate) (book z)) := by
  let d := pick ctx xs (neg (goal A))
  let c := pick ctx cs (neg (goal A))
  have e := start (Δ := Δ) A (seed A w d c log stack trees) N (mid N s x (lengthTwo k)) d w
  have base := beginVerified A x k (Proof.conjLeft (Proof.conjRight store))
    (Context.select (Store.current store) denied)
  have first := moveDestinations (Annotation.head (Annotation.head e)) (Proof.conjIntro safe past)
  have gradeOk := Minimum.grade A (Proof.conjLeft budget)
  exact .conjRight (.conjRight ((destinationFamily A ok).through (extra := .zero) budget
    (.conjIntro base (.conjIntro gradeOk first)) (withinSelf _)))

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
