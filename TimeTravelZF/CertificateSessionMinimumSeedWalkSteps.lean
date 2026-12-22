import TimeTravelZF.CertificateSessionMinimumSeedWalk
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Library.Partial
open TreeScan.Travel.Inputs.Archive.Links (compatible)
open TreeScan.Travel.Inputs.Archive.Links
open Library.Partial.Walk
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g : Term n}
set_option maxHeartbeats 750000

def pairStep (r s : Term n) (j : Nat) (hj : j = 6 ∨ j = 7)
    (l : Proof Δ (TermLink.link d u v a b)) (h : Proof Δ (TermLink.link d u v c e)) :
    Proof Δ (link r s u v d (joinCode j a c) (joinCode j b e)) := by
  have lt : j ≤ 7 := by omega
  refine .conjIntro (Inaccessible.Induction.Transfer.Specialize.atomShape j lt _ _) (.impIntro ?_)
  let G := Formula.conj (ready r u d (joinCode j a c)) (ready s v d (joinCode j b e))
  have z : Proof (G :: Δ) G := .logical (.premise .zero)
  exact (readPair z.conjLeft j hj a c).eqTrans
    ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode (PRA.under G l) (PRA.under G h))).eqTrans
      (readPair z.conjRight j hj b e).symmEq)

def negative (l : Proof Δ (link r s u v d a b)) :
    Proof Δ (link r s u v d (tagTerm 8 a) (tagTerm 8 b)) := by
  refine .conjIntro (Signature.negate l.conjLeft) (.impIntro ?_)
  let G := Formula.conj (ready r u d (tagTerm 8 a)) (ready s v d (tagTerm 8 b))
  have z : Proof (G :: Δ) G := .logical (.premise .zero)
  have h := (PRA.under G l.conjRight).impElim (.conjIntro
    (below z.conjLeft (bodySmaller _ _)) (below z.conjRight (bodySmaller _ _)))
  exact (at8 true a _ _ (room z.conjLeft)).eqTrans
    ((mapTwo .nodeCode (.refl _) h).eqTrans (at8 true b _ _ (room z.conjRight)).symmEq)

def both (l : Proof Δ (link r s u v d a b)) (h : Proof Δ (link r s u v d c e)) :
    Proof Δ (link r s u v d (joinCode 9 a c) (joinCode 9 b e)) := by
  refine .conjIntro (Signature.both l.conjLeft h.conjLeft) (.impIntro ?_)
  let G := Formula.conj (ready r u d (joinCode 9 a c)) (ready s v d (joinCode 9 b e))
  have z : Proof (G :: Δ) G := .logical (.premise .zero)
  have x := (PRA.under G l.conjRight).impElim (.conjIntro
    (below z.conjLeft (leftSmaller _ _ _)) (below z.conjRight (leftSmaller _ _ _)))
  have y := (PRA.under G h.conjRight).impElim (.conjIntro
    (below z.conjLeft (rightSmaller _ _ _)) (below z.conjRight (rightSmaller _ _ _)))
  exact (at9 true a c _ _ (room z.conjLeft)).eqTrans
    ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode x y)).eqTrans (at9 true b e _ _ (room z.conjRight)).symmEq)

def atNext (z : Proof Δ (ready r u d (tagTerm 11 a))) :
    Proof Δ (.eq (visit r u d (tagTerm 11 a)) (tagTerm 11 (visit r u (.unary .succ d) a))) :=
  (at11 true a _ _ (room z)).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo (paramCourse (step true)) (mapTwo .pairCode (.refl _) (subSucc r d).symmEq) (.refl _)))

def binder (l : Proof Δ (link r s u v (.unary .succ d) a b)) :
    Proof Δ (link r s u v d (tagTerm 11 a) (tagTerm 11 b)) := by
  refine .conjIntro (Signature.bind (Raise.numeralLe 10 11 (by decide)) l.conjLeft) (.impIntro ?_)
  let G := Formula.conj (ready r u d (tagTerm 11 a)) (ready s v d (tagTerm 11 b))
  have z : Proof (G :: Δ) G := .logical (.premise .zero)
  have h := (PRA.under G l.conjRight).impElim (.conjIntro
    (down z.conjLeft (bodySmaller _ _)) (down z.conjRight (bodySmaller _ _)))
  exact (atNext z.conjLeft).eqTrans ((mapTwo .nodeCode (.refl _) h).eqTrans (atNext z.conjRight).symmEq)

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
