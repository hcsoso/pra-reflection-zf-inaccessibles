import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthProtocol
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsWidthShell
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program

open Uniform.Fields.SeedScanner
open BodyInduction (entry termStep)
open BodyInduction.Scope (next3)
open Descent.Width (wide fits)
open NumberLift (fixed)
namespace Check

def binary {k : Nat} (lo : 3 ≤ k) (hi : k < 5) (h : Proof Δ (data s)) (t : Proof Δ (tag s k))
    (l : Proof Δ (result z (left s) v)) (r : Proof Δ (result z (right s) w)) :
    Proof Δ (result z s (binaryNode k s v w)) := by
  have fa := (Label.transfer (binaryEq lo hi h t).symmEq (graphLabel z h)).child.child
  have p := parts lo hi h t
  have hx := termFixed p.conjLeft
  have hy := termFixed p.conjRight
  have lt := slotBoundAt z h
  have a := pairChild h l
  have b := pairChild h r
  have x := repLabel hx (incBound (incBound (fitOfGap (Δ := Δ) (zeroAdd (level z s)))))
  have y := repLabel hy (incBound (fitOfGap (Δ := Δ) (zeroAdd (.unary .succ (level z s)))))
  exact wideChoice _
    (readTree _ _ _ _ (readTree _ _ _ _
      (readLink _ _ _ _ _ _ x y (Width.keep _ _ a) (Width.keep _ _ b)
        (binaryApply k lo hi false _ hx hy lt fa.right.right))))
    (giveTree _ _ _ hx fa.bind
      (giveTree _ _ _ hy fa (Width.keep _ _
        (giveLink _ _ _ fa.left fa.right.left fa.right.right (Width.keep _ _ a) (Width.keep _ _ b)
          (binaryApply k lo hi true _ hx hy lt fa.right.right)))))

def casesFor : Cases machine where
  variableCase := by
    intro n Δ s z h t
    change Proof Δ (result z s ((varNode (.var 0)).subst (Scan.inputs s .zero .zero)))
    rw [varNodeSub]
    exact varCase z h t
  zeroCase := by
    intro n Δ s z h t
    change Proof Δ (result z s ((zeroNode (.var 0)).subst (Scan.inputs s .zero .zero)))
    rw [zeroNodeSub]
    exact zeroCase z h t
  succ := by
    intro n Δ s z v h t p
    change Proof Δ (result z s ((unaryNode (.var 0) (.var 1)).subst (Scan.inputs s v .zero)))
    rw [unaryNodeSub]
    exact unary h t p
  binary := by
    intro n k Δ s z v w lo hi h t l r
    change Proof Δ (result z s ((binaryDispatch (.var 0) (.var 1) (.var 2)).subst (Scan.inputs s v w)))
    rw [binaryDispatchSub]
    exact wideEq (dispatchEq lo hi t v w) (binary lo hi h t l r)

end Check

def checked (z f : Term n)
    (ht : Proof Δ (Bounds.inTerm k t)) (hj : Proof Δ (Internal.lower .one j))
    (can : Proof Δ (NumberLift.canonical g)) (rows : Proof Δ (args k (.numeral 2) g)) :
    Proof Δ (Width.wide (two (Width.sizeAt k z)) (run machine t f k j g)) :=
  Check.execute Check.casesFor z f ht hj can rows

theorem runSub (σ : Fin n → Term m) (M : Machine) (t f k j g : Term n) :
    (run M t f k j g).subst σ =
      run M (t.subst σ) (f.subst σ) (k.subst σ) (j.subst σ) (g.subst σ) := by
  simp only [run,seed,frame,cons,BodyInduction.twice,Term.subst_binary]

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
