import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsDriver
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

def repMap (h : Proof Δ (.eq t a)) (e : Proof Δ (.eq j b)) :
    Proof Δ (.eq (rep t j) (rep a b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode h (.refl _)))
    (mapOne AuxCode.same (mapTwo .pairCode (mapOne .succ e) (.refl _)))))

def argsMap (ek : Proof Δ (.eq k i)) (ed : Proof Δ (.eq d b)) (eg : Proof Δ (.eq g a))
    (h : Proof Δ (args i b a)) : Proof Δ (args k d g) :=
  liveEq (mapTwo (Prefix.before argTest) ek (mapTwo .pairCode ed eg)).symmEq h

theorem argsSub (k d g : Term n) (σ : Fin n → Term m) :
    (args k d g).subst σ = args (k.subst σ) (d.subst σ) (g.subst σ) := by
  simp only [args,pair,Prefix.below,Prefix.holds,nonzeroTerm,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_zero]

theorem argSub (i a : Term n) :
    (present (snd (.var 1)) (rep (tagTerm 0 (.var 0)) (plus (.var 0) (fst (.var 1))))).subst
      (slots i a) = present (snd a) (rep (tagTerm 0 i) (plus i (fst a))) := by
  simp only [present,rep,tagTerm,joinCode,targetJoin,plus,fst,snd,pair,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,Term.subst]
  rfl

def argGet (h : Proof Δ (args k d g)) (le : Proof Δ (Internal.lower k (.unary .succ i))) :
    Proof Δ (present g (rep (tagTerm 0 i) (plus i d))) := by
  have e := Prefix.get argTest h le
  refine memTransport (pairFields.right d g).symmEq
    (repMap (.refl _) (mapTwo .add (.refl _) (pairFields.left d g).symmEq)) ?_
  change Proof Δ (present (snd (pair d g)) (rep (tagTerm 0 i) (plus i (fst (pair d g)))))
  rw [← argSub]
  exact (Test.correct _ (.eq _ _)).take (equalLive (σ := slots i (pair d g)) e)

def argPut (h : Proof Δ (args i d g)) (e : Proof Δ (present g (rep (tagTerm 0 i) (plus i d)))) :
    Proof Δ (args (.unary .succ i) d g) := by
  have m := memTransport (pairFields.right d g)
    (repMap (.refl _) (mapTwo .add (.refl _) (pairFields.left d g))) e
  change Proof Δ (present (snd (pair d g)) (rep (tagTerm 0 i) (plus i (fst (pair d g))))) at m
  rw [← argSub] at m
  exact Prefix.append argTest h
    (liveEq ((Test.correct _ (.eq _ _)).give m).symmEq (.succNotZero _))

def fromRows (h : Proof Δ (rows k g)) : Proof Δ (args k .zero g) := by
  let A := Formula.imp (rows (.var 0) (rise g)) (args (.var 0) .zero (rise g))
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,rowsSub,argsSub,dropRise,Term.subst_zero,
        Term.subst,Fin.cases_zero]
      exact .impIntro (Prefix.start argTest _)
    · simp only [A,atSuccessor,Formula.subst,rowsSub,argsSub,stepRise,Term.subst_zero,
        Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (argPut (.impElim (.logical (.premise (.succ .zero)))
        (Prefix.previous rowTest (.logical (.premise .zero)))) ?_))
      exact memTransport (.refl _) ((repMap (.refl _) (addZero _)).eqTrans
        (Consistency.rawRep _ .zero).symmEq) (rowGet (.logical (.premise .zero)) (withinSelf _))
  have y := Proof.allElim k r
  simp only [A,Formula.instantiate,Formula.subst,rowsSub,argsSub,dropRise,Term.subst_zero,
    Term.subst,Fin.cases_zero] at y
  exact y.impElim h

abbrev Raised := ∀ {n : Nat} {Δ : List (Formula n)} (i j : Term n),
  Proof Δ (.eq (.unary LiftNumber.obj (rep (tagTerm 0 i) j)) (rep (tagTerm 0 i) (.unary .succ j)))

def raiseArgs (R : Raised) (h : Proof Δ (args k d g)) :
    Proof Δ (args k (.unary .succ d) (AddressCode.liftO g)) := by
  let A := Formula.imp (args (.var 0) (rise d) (rise g))
    (args (.var 0) (.unary .succ (rise d)) (AddressCode.liftO (rise g)))
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,argsSub,dropRise,Term.subst_zero,
        AddressCode.liftO,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro (Prefix.start argTest _)
    · simp only [A,atSuccessor,Formula.subst,argsSub,stepRise,Term.subst_zero,
        AddressCode.liftO,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (argPut (.impElim (.logical (.premise (.succ .zero)))
        (Prefix.previous argTest (.logical (.premise .zero)))) ?_))
      exact memTransport (TreeScan.imageEq _ _).symmEq
        ((repMap (.refl _) (addSucc _ _)).eqTrans (R _ _).symmEq)
        (mapMember LiftNumber.obj (argGet (.logical (.premise .zero)) (withinSelf _)))
  have y := Proof.allElim k r
  simp only [A,Formula.instantiate,Formula.subst,argsSub,dropRise,Term.subst_zero,
    AddressCode.liftO,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero] at y
  exact y.impElim h

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
