import TimeTravelZF.CertificateSessionMinimumSeedWalkSteps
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

def changeSource (p : Proof Δ (.eq x a)) (q : Proof Δ (.eq y b))
    (h : Proof Δ (link r s u v d a b)) :
    Proof Δ (link r s u v d x y) := by
  refine .conjIntro (join (formulaEq p) (join h.conjLeft (formulaEq q.symmEq))) (.impIntro ?_)
  let G := Formula.conj (ready r u d x) (ready s v d y)
  have z : Proof (G :: Δ) G := .logical (.premise .zero)
  have l := PRA.under G p
  have k := PRA.under G q
  have a' : Proof (G :: Δ) (ready r u d a) :=
    .conjIntro (replaceBound (.refl _) l z.conjLeft.conjLeft) z.conjLeft.conjRight
  have b' : Proof (G :: Δ) (ready s v d b) :=
    .conjIntro (replaceBound (.refl _) k z.conjRight.conjLeft) z.conjRight.conjRight
  exact (Walk.change true _ _ l).eqTrans
    (((PRA.under G h.conjRight).impElim (.conjIntro a' b')).eqTrans (Walk.change true _ _ k).symmEq)

def args (r s u v d a b : Term n) : Fin 7 → Term n :=
  Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b Fin.elim0))))))

def unaryLaw (j : Nat) (d : Term 9) :=
  Formula.imp (.eq (.var 7) (tagTerm j (.var 5))) (.imp (.eq (.var 8) (tagTerm j (.var 6)))
    (.imp (link (.var 0) (.var 1) (.var 2) (.var 3) d (.var 5) (.var 6))
      (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7) (.var 8))))

def negativeLaw : Proof [] (unaryLaw 8 (.var 4)) :=
  .impIntro (.impIntro (.impIntro (changeSource (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (negative (.logical (.premise .zero))))))

def binderLaw : Proof [] (unaryLaw 11 (.unary .succ (.var 4))) :=
  .impIntro (.impIntro (.impIntro (changeSource (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (binder (.logical (.premise .zero))))))

def binaryLaw (j : Nat) (child : Term 11 → Term 11 → Formula 11) :=
  Formula.imp (.eq (.var 9) (joinCode j (.var 5) (.var 7))) (.imp (.eq (.var 10) (joinCode j (.var 6) (.var 8)))
    (.imp (child (.var 5) (.var 6)) (.imp (child (.var 7) (.var 8))
      (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 9) (.var 10)))))

def bothLaw : Proof [] (binaryLaw 9 (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :=
  .impIntro (.impIntro (.impIntro (.impIntro
    (changeSource (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (both (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def pairLaw (j : Nat) (h : j = 6 ∨ j = 7) :
    Proof [] (binaryLaw j (TermLink.link (.var 4) (.var 2) (.var 3))) :=
  .impIntro (.impIntro (.impIntro (.impIntro
    (changeSource (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (pairStep _ _ j h (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
