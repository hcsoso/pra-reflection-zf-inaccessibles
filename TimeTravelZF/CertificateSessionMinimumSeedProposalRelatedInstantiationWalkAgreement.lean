import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationWalkLogic
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
open Script.Scan Inputs Inputs.Archive Inputs.Archive.Links
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Grid Birth Anchor ObjectWalk
variable {g x y t a b d i j k m r v w : Term n}
set_option maxRecDepth 6800
set_option maxHeartbeats 240000


def Close (op : Program 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {r k b x y a : Term n},
    Proof Δ (ShiftLink.reads r k b x y) → Proof Δ (Internal.lower r a) →
    Proof Δ (NumberLift.term a) → ∀ i : Term n,
    Proof Δ (.eq (Fusion.closeAt i y a) (Fusion.closeAt i x (substNum op b a (plus i k))))

namespace Reading
variable (op : Program 3)
open Library.Partial
open Inputs.Archive.Links.Cert.Vault.Dynamic
open Inaccessible.Induction Aux.Replay
open Annotation (consEq)
open NumberLift (fixed)
variable {f h s u z : Term n}

variable (close : Close op)
include close
section
variable {op}
variable (H : (Frame op) Δ f r s g t k u v)
include H

def Frame.term (le : Proof Δ (Internal.lower f (.unary .succ a)))
    (reg : Proof Δ (NumberLift.term a)) :
    Proof Δ (.eq (Walk.result true a s u)
      (Walk.result true (substNum op (snd k) a (plus (Rename.depth u s) (fst k))) t v)) :=
  (close H.param (extendBound H.fit (withinPrev le)) reg (Rename.depth u s)).eqTrans
    (mapTwo (Walk.op true) (.refl _) (mapTwo .pairCode H.depth (.refl _)))

def Frame.row (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.pairEq (j := 4) tag) (lift5 op (snd k) _ _ _) fun J => ?_
  have h := NumberLift.parts ((Elevate.read5 _ _).symmEq.eqTrans J.reg)
  exact (Project.rowValue _ _ _ _).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.term close (leftSmaller _ _ _) h.conjLeft)).eqTrans (Project.rowValue _ _ _ _).symmEq)

def Frame.pair6 (tag : Proof Δ (.eq (hd f) (.numeral 6))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.pairEq (j := 5) tag) (lift6 op (snd k) _ _ _) fun J => ?_
  have h := NumberLift.parts ((Elevate.read6 _ _).symmEq.eqTrans J.reg)
  exact (Walk.terms true 6 (by decide) _ _ _ _).eqTrans ((mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (J.term close (leftSmaller _ _ _) h.conjLeft)
      (J.term close (rightSmaller _ _ _) h.conjRight))).eqTrans
        (Walk.terms true 6 (by decide) _ _ _ _).symmEq)

def Frame.pair7 (tag : Proof Δ (.eq (hd f) (.numeral 7))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.pairEq (j := 6) tag) (lift7 op (snd k) _ _ _) fun J => ?_
  have h := NumberLift.parts ((Elevate.read7 _ _).symmEq.eqTrans J.reg)
  exact (Walk.terms true 7 (by decide) _ _ _ _).eqTrans ((mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (J.term close (leftSmaller _ _ _) h.conjLeft)
      (J.term close (rightSmaller _ _ _) h.conjRight))).eqTrans
        (Walk.terms true 7 (by decide) _ _ _ _).symmEq)
omit close in
def Frame.from10 (hi : Proof Δ (Internal.lower (hd f) (.numeral 10))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 10) (hd f)) (Q := upper (.numeral 10) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).object (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).number (PairRange.strictBound assumeEq)

omit close in
def Frame.from9 (hi : Proof Δ (Internal.lower (hd f) (.numeral 9))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 9) (hd f)) (Q := upper (.numeral 9) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).both (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from10 (PairRange.strictBound assumeEq)

omit close in
def Frame.from8 (hi : Proof Δ (Internal.lower (hd f) (.numeral 8))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 8) (hd f)) (Q := upper (.numeral 8) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).negative (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from9 (PairRange.strictBound assumeEq)

def Frame.from7 (hi : Proof Δ (Internal.lower (hd f) (.numeral 7))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 7) (hd f)) (Q := upper (.numeral 7) (hd f))
    (Internal.compare _ _) ?_ ?_
  · have tag := PairRange.antisymm (PRA.under (Internal.lower (.numeral 7) (hd f)) hi) assumeEq
    exact (H.weaken _).pair7 close tag
  · exact (H.weaken _).from8 (PairRange.strictBound assumeEq)

def Frame.from6 (hi : Proof Δ (Internal.lower (hd f) (.numeral 6))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 6) (hd f)) (Q := upper (.numeral 6) (hd f))
    (Internal.compare _ _) ?_ ?_
  · have tag := PairRange.antisymm (PRA.under (Internal.lower (.numeral 6) (hd f)) hi) assumeEq
    exact (H.weaken _).pair6 close tag
  · exact (H.weaken _).from7 close (PairRange.strictBound assumeEq)

def Frame.from5 (hi : Proof Δ (Internal.lower (hd f) (.numeral 5))) :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 5) (hd f)) (Q := upper (.numeral 5) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).row close (PairRange.antisymm (PRA.under _ hi) assumeEq)
  · exact (H.weaken _).from6 close (PairRange.strictBound assumeEq)

def Frame.agree :
    Proof Δ (Project.same f s g t u v) := by
  refine casesOf (P := Internal.lower (.numeral 4) (hd f)) (Q := upper (.numeral 4) (hd f))
    (Internal.compare _ _) ?_ ?_
  · exact (H.weaken _).small assumeEq
  · exact (H.weaken _).from5 close (PairRange.strictBound assumeEq)

end

def establish (ih : Proof Δ ((below op) k u v (Project.index f r h s g t))) :
    Proof Δ ((claim op) f r h s g t k u v) := by
  let P := Formula.eq f h
  let Q := (conditions op) f r s g t k u v
  have e : Proof (P :: Δ) (.eq (Project.index f r f s g t) (Project.index f r h s g t)) :=
    mapTwo .pairCode (.refl _) (mapTwo .pairCode (mapTwo .pairCode assumeEq (.refl _)) (.refl _))
  have prior := (mapTwo (Inputs.check (test op)) e (.refl _)).eqTrans (PRA.under P ih)
  exact .impIntro (.impIntro (Frame.agree close ((make op) (PRA.under Q prior) (.logical (.premise .zero)))))

def next (ih : Proof Δ ((below op) k u v i)) : Proof Δ ((below op) k u v (.unary .succ i)) := by
  have z := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst (snd i)))
    (PairRange.allPairs (snd (snd i)))).eqTrans (PairRange.allPairs (snd i))
  have idx := (mapTwo .pairCode (PairRange.allPairs (fst i)) z).eqTrans (PairRange.allPairs i)
  have one := establish op close (f := fst (fst i)) (r := snd (fst i))
    (h := fst (fst (snd i))) (s := snd (fst (snd i))) (g := fst (snd (snd i))) (t := snd (snd (snd i)))
    ((mapTwo (Inputs.check (test op)) idx (.refl _)).eqTrans ih)
  rw [← (inst op)] at one
  have ok := ((testEq op) _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op)).give one)
  exact (Inputs.yes ((mapTwo (test op) idx.symmEq (.refl _)).eqTrans ok)).eqTrans ih

def all (k u v i : Term n) : Proof Δ ((below op) k u v i) := by
  let e := Project.env k u v
  let A := Inputs.passes (test op) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test op) e
    · simp only [A,Inputs.passes,Inputs.bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = Project.env (rise k) (rise u) (rise v) := by simp only [e,Project.env,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (next op close (k := rise k) (u := rise u) (v := rise v) (i := .var 0) assumeEq)
  unfold below Inputs.passes Inputs.bad
  simpa only [A,Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


end Reading


def agree (op : Program 3) (close : Close op) : ShiftLink.AgreementAt op := by
  intro n Δ g k p y v reg rd
  let f := D op p g k
  let a := Env.nums v
  let b := Env.nums y
  let u := pair g a
  let z := pair f b
  let index := pair k p
  have l := Library.Partial.Walk.beginAt (Δ := Δ) g a
  have r := Library.Partial.Walk.beginAt (Δ := Δ) f b
  have base := (mapTwo .add l.depth (pairFields.left k p)).eqTrans (zeroAdd k)
  have e : Proof Δ (.eq (D op (snd index) g (plus (Rename.depth u g) (fst index))) f) :=
    mapThree _ (.refl _) base (pairFields.right _ _)
  have ok := Reading.pack op e (withinSelf g) (Rename.initial g a) (Rename.initial f b)
    (l.depth.eqTrans r.depth.symmEq)
    (ShiftLink.change rd (pairFields.left _ _) (pairFields.right _ _)
      (pairFields.right _ _) (pairFields.right _ _)) reg
  have value := Reading.earlier op (Reading.all op close index u z
    (.unary .succ (Cert.Vault.Dynamic.Project.index g g g g f f))) (withinSelf _) ok
  exact (Library.Partial.Walk.start true g a).eqTrans
    (value.eqTrans (Library.Partial.Walk.start true f b).symmEq)

def fromTerms (op : Program 3) (close : Close op) := ShiftLink.scheme op (agree op close)
end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
end TimeTravelZF.Aux.Replay.Numeric.Internal
