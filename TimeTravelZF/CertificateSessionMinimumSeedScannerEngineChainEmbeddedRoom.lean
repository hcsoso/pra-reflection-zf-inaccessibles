import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPositiveRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace EmbeddedRoom
open Arithmetic.Certificate.Uniform.Fields Arithmetic.Certificate.Uniform Arithmetic.Certificate
open Arithmetic.Certificate.Uniform.Fields.SeedScanner
open ObjectRoom (pairAt pair0 pair1 joinValid bind widen)
open Occurrence Inputs TreeScan.Pure
/-- r decreases only at binders. Its initial value and the initial
number of object slots are the two components of k. -/
def limit (k r : Term n) := plus (Rename.depth k r) (snd k)
def resultAt (f r k : Term n) := ObjectRoom.valid (limit k r) (.unary TriggerKeys.embedCode f)
def premises (f r k : Term n) :=
  Formula.conj (Internal.lower r f) (.conj (Internal.lower (fst k) r) (fitsAt (limit k r) f))
def claim (f r k : Term n) := Formula.imp (premises f r k) (resultAt f r k)
def schema : Formula 3 := claim (.var 0) (.var 1) (.var 2)
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum
theorem inst (f r k : Term n) : schema.subst (input f r k) = claim f r k := by
  simp only [schema,claim,premises,limit,resultAt,ObjectRoom.valid,Bounds.valid,Bounds.fitsWidth,scopeValue,Term.subst_one,Term.subst_ternary,Internal.lower,
    fitsAt,nonzeroTerm,Formula.neg,fst,snd,plus,Rename.depth,input,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

open Archive.Links.Cert.Vault.Special.Support.Check.Origin.Weight (selectors)
def test : Program 2 := .comp (Test.code schema) selectors
def below (k i : Term n) := Inputs.passes test i k

def testEq (f r k : Term n) :
    Proof Δ (.eq (.binary test (pair f r) k) (.app (Test.code schema) (input f r k))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair f r) (Fin.cases k Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) (pair f r)) := .equation (.proj 0 ys)
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys selectors)
    (ys := input f r k) (.equation (.comp _ selectors ys)) ?_
  exact Annotation.consEq ((unaryComp .leftCode _ ys idx).eqTrans (pairFields.left _ _))
    (Annotation.consEq ((unaryComp .rightCode _ ys idx).eqTrans (pairFields.right _ _))
      (Annotation.consEq (.equation (.proj 1 ys)) (fun j => Fin.elim0 j)))


def earlier (ih : Proof Δ (below k i)) (lt : Proof Δ (Internal.lower i (.unary .succ (pair f r))))
    (room : Rename.Room Δ f r k) (sc : Proof Δ (fitsAt (limit k r) f)) :
    Proof Δ (resultAt f r k) := by
  have h := (Test.correct _ free).take ((testEq f r k).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at h
  exact .impElim h (.conjIntro room.fits (.conjIntro room.cap sc))

structure Frame (Δ : List (Formula n)) (f r k : Term n) where
  ih : Proof Δ (below k (pair f r))
  room : Rename.Room Δ f r k
  scope : Proof Δ (fitsAt (limit k r) f)

def Frame.change (H : Frame Δ f r k) (e : Proof Δ (.eq f g)) : Frame Δ g r k :=
  ⟨(mapTwo (Inputs.check test) (mapTwo .pairCode e.symmEq (.refl _)) (.refl k)).eqTrans H.ih,
    H.room.change e,liveEq (mapTwo scopedZF (.refl _) e) H.scope⟩

def Frame.weaken (H : Frame Δ f r k) (P : Formula n) : Frame (P :: Δ) f r k :=
  ⟨PRA.under P H.ih,⟨PRA.under P H.room.fits,PRA.under P H.room.cap⟩,PRA.under P H.scope⟩

def recode (eq : Proof Δ (.eq a b)) (ok : Proof Δ (ObjectRoom.valid d b)) : Proof Δ (ObjectRoom.valid d a) :=
  ObjectRoom.move eq ok

def atom (j : Nat) (lt : j < 2) (H : Frame Δ (joinCode j a b) r k) :
    Proof Δ (resultAt (joinCode j a b) r k) := by
  have bound := Inst.strip (slotBound (d := limit k r) (x := atomWidth a b)
    (liveEq (scopeOpen _ _ _ (atomArity j lt a b)) H.scope))
  have m := maxBounds (Δ := Δ) a b
  have l := extendBound bound (incBound (.conjLeft m))
  have q := extendBound bound (incBound (.conjRight m))
  refine recode (Rename.embedAtom j lt a b) ?_
  match j with
  | 0 => exact ObjectRoom.pairAt (pair0 _ _) l q
  | 1 => exact ObjectRoom.pairAt (pair1 _ _) l q
  | j+2 => exact False.elim (by omega)

def negative (H : Frame Δ (negCode a) r k) : Proof Δ (resultAt (negCode a) r k) := by
  have l := bodySmaller (Δ := Δ) (.numeral 2) a
  exact recode (embedNeg a) (Bounds.transport (ObjectRoom.neg _).symmEq
    (earlier H.ih (sameLevel H.room.fits l) (H.room.below l) (liveEq (negScope _ _) H.scope)))

def joined (H : Frame Δ (sourceJoin a b) r k) : Proof Δ (resultAt (sourceJoin a b) r k) := by
  have l := leftSmaller (Δ := Δ) (.numeral 3) a b
  have q := rightSmaller (Δ := Δ) (.numeral 3) a b
  have sc := joinScope H.scope
  exact recode (embedJoin a b) (joinValid
    (earlier H.ih (sameLevel H.room.fits l) (H.room.below l) (.conjLeft sc))
    (earlier H.ih (sameLevel H.room.fits q) (H.room.below q) (.conjRight sc)))

def quantified (H : Frame Δ (existsCode a) r k) : Proof Δ (resultAt (existsCode a) r k) := by
  have l := bodySmaller (Δ := Δ) (.numeral 4) a
  have dep := (mapTwo .add (H.room.deeper l) (.refl (snd k))).eqTrans (succAdd _ _)
  have child := earlier H.ih (TreeScan.underBinder H.room.fits l) (H.room.bind l)
    (liveEq (mapTwo scopedZF dep.symmEq (.refl _)) (existsScope H.scope))
  exact recode (embedExists a) (ObjectRoom.bind (widen dep child))

def Frame.run (H : Frame Δ f r k) : Proof Δ (resultAt f r k) := by
  refine byFormula H.scope ?_
  intro j lt
  refine .impIntro ?_
  have eq : Proof (Formula.eq f (tagTerm j (tl f)) :: Δ) (.eq f (tagTerm j (tl f))) := assumeEq
  have H' := (H.weaken _).change eq
  refine recode (mapOne TriggerKeys.embedCode eq) ?_
  match j with
  | 0 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 0 (tl f)) :: Δ) 0 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (atom 0 (by decide) (H'.change e))
  | 1 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 1 (tl f)) :: Δ) 1 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (atom 1 (by decide) (H'.change e))
  | 2 => exact negative H'
  | 3 =>
    have e := syntaxPair (Δ := Formula.eq f (tagTerm 3 (tl f)) :: Δ) 3 (tl f)
    exact recode (mapOne TriggerKeys.embedCode e) (joined (H'.change e))
  | 4 => exact quantified H'
  | j+5 => exact False.elim (by omega)


def establish (ih : Proof Δ (below k (pair f r))) : Proof Δ (claim f r k) := by
  let P := premises f r k
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  exact .impIntro (Frame.run ⟨PRA.under P ih,⟨.conjLeft h,.conjLeft (.conjRight h)⟩,
    .conjRight (.conjRight h)⟩)

def next (ih : Proof Δ (below k i)) :
    Proof Δ (below k (.unary .succ i)) := by
  have one := establish (f := fst i) (r := snd i)
    ((mapTwo (Inputs.check test) (PairRange.allPairs i) (.refl _)).eqTrans ih)
  rw [← inst] at one
  have h := (testEq _ _ _).eqTrans ((Test.correct _ free).give one)
  exact (Inputs.yes ((mapTwo test (PairRange.allPairs i).symmEq (.refl _)).eqTrans h)).eqTrans ih

def all (k i : Term n) : Proof Δ (below k i) := by
  let A := Inputs.passes test (.var 0) (rise k)
  have p : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty test k
    · simp only [A,Inputs.passes,Inputs.bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (next (i := .var 0) assumeEq)
  unfold below Inputs.passes Inputs.bad
  simpa only [A,Inputs.passes,Inputs.bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i p

def preserve (sc : Proof Δ (fitsAt d f)) : Proof Δ (ObjectRoom.valid d (.unary TriggerKeys.embedCode f)) := by
  have z := (mapTwo .sub (pairFields.left (Γ := Δ) f d) (.refl f)).eqTrans (diffSelf _)
  have eq := (mapTwo .add z (pairFields.right f d)).eqTrans (zeroAdd d)
  have h := earlier (all (Rename.key f d) (.unary .succ (pair f f))) (withinSelf _)
    (Rename.initial f d) (liveEq (mapTwo scopedZF eq.symmEq (.refl _)) sc)
  exact widen eq h

def render (sc : Proof Δ (fitsAt d f)) : Proof Δ (ObjectRoom.valid d (rendered f)) :=
  recode (renderOpen _) (preserve (ImageScope.preserve sc))
end EmbeddedRoom

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal

