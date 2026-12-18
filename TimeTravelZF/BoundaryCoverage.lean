import TimeTravelZF.BoundaryEarlier
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def edge (x z a b m : Term n) := Formula.imp (companion x a b) (mem m (pair x z))
def point (x w : Term n) :=
  edge x (fst w) (Env.get (fst (snd w)) x) (Env.get (fst (snd w)) (fst w)) (snd (snd w))
def pointSchema : Formula 2 := point (.var 0) (.var 1)
theorem pointFree : QuantifierFree pointSchema := .imp (.eq _ _) (.eq _ _)
theorem pointInst (x w : Term n) :
    pointSchema.subst (Fin.cases x (Fin.cases w Fin.elim0)) = point x w := by
  simp only [pointSchema,point,edge,companion,mem,pair,fst,snd,Env.get,
    Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst]
  all_goals rfl

def pointTest := Test.code pointSchema
def row (z p : Term n) := Inputs.passes pointTest z (pair z p)
def rowSchema : Formula 2 := row (.var 0) (.var 1)
theorem rowFree : QuantifierFree rowSchema := .eq _ _
theorem rowInst (z p : Term n) :
    rowSchema.subst (Fin.cases z (Fin.cases p Fin.elim0)) = row z p := by
  simp only [rowSchema,row,Inputs.passes,Inputs.bad,pair,Formula.subst,Term.subst_binary,
    Term.subst_zero,Term.subst]
  all_goals rfl

def rowTest := Test.code rowSchema
def covers (d m : Term n) := Formula.conj (earlier d)
  (Inputs.passes rowTest (Travel.size d) (pair d m))

def pointFields (x z d m : Term n) (ea : Proof Δ (.eq (Env.get d x) a))
    (eb : Proof Δ (.eq (Env.get d z) b)) :
    let w := pair z (pair d m)
    Proof Δ (.eq (.ternary Lists.companionTest x (Env.get (fst (snd w)) x)
      (Env.get (fst (snd w)) (fst w))) (.ternary Lists.companionTest x a b)) ×
    Proof Δ (.eq (.binary Lists.member (snd (snd w)) (pair x (fst w)))
      (.binary Lists.member m (pair x z))) := by
  have ez := pairFields.left (Γ := Δ) z (pair d m)
  have er := pairFields.right (Γ := Δ) z (pair d m)
  have ed := (mapOne .leftCode er).eqTrans (pairFields.left _ _)
  have em := (mapOne .rightCode er).eqTrans (pairFields.right _ _)
  exact ⟨mapThree Lists.companionTest (.refl x) ((mapTwo getDefault ed (.refl _)).eqTrans ea)
    ((mapTwo getDefault ed ez).eqTrans eb),mapTwo Lists.member em (mapTwo .pairCode (.refl x) ez)⟩

def readMark (ok : Proof Δ (covers d m)) (hx : Proof Δ (slot d x a))
    (hz : Proof Δ (slot d z b)) (h : Proof Δ (companion x a b)) :
    Proof Δ (mem m (pair x z)) := by
  have r : Proof Δ (row z (pair d m)) := by
    rw [← rowInst]
    exact (Test.correct _ rowFree).take (Inputs.read (.conjRight ok) (Grid.inside hz))
  have q : Proof Δ (point x (pair z (pair d m))) := by
    rw [← pointInst]
    exact (Test.correct _ pointFree).take (Inputs.read r
      (keyBefore (earlierRead (.conjLeft ok) hz) h))
  have e := pointFields x z d m (Inputs.value hx) (Inputs.value hz)
  exact e.2.symmEq.eqTrans (.impElim q (e.1.eqTrans h))

def buildRow (f : ∀ {P : Formula n} {x : Term n},
    Proof (P :: Δ) (Internal.lower z (.unary .succ x)) →
    Proof (P :: Δ) (edge x z (Env.get d x) (Env.get d z) m)) :
    Proof Δ (row z (pair d m)) := by
  let x := Inputs.witness pointTest z (pair z (pair d m))
  let P := Internal.lower z (.unary .succ x)
  refine Inputs.certify (.impIntro ?_)
  have q : Proof (P :: Δ) (point x (pair z (pair d m))) := by
    have e := pointFields (Δ := P :: Δ) x z d m (.refl _) (.refl _)
    have h := f (P := P) (x := x) assumeEq
    exact .impIntro ((PRA.under _ e.2).eqTrans (.impElim (PRA.under _ h)
      ((PRA.under _ e.1.symmEq).eqTrans assumeEq)))
  rw [← pointInst] at q
  exact (Test.correct _ pointFree).give q

def build (ok : Proof Δ (earlier d))
    (f : ∀ {P Q : Formula n} {x z : Term n}, Proof (Q :: P :: Δ) (Inputs.inRange d z) →
      Proof (Q :: P :: Δ) (Internal.lower z (.unary .succ x)) →
      Proof (Q :: P :: Δ) (edge x z (Env.get d x) (Env.get d z) m)) :
    Proof Δ (covers d m) := by
  let z := Inputs.witness rowTest (Travel.size d) (pair d m)
  let P := Inputs.inRange d z
  refine .conjIntro ok (Inputs.certify (.impIntro ?_))
  have r : Proof (P :: Δ) (row z (pair d m)) :=
    buildRow fun {Q x} h => f (P := P) (Q := Q) (z := z) (PRA.under Q assumeEq) h
  rw [← rowInst] at r
  exact (Test.correct _ rowFree).give r
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
