import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineExposure
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}

def call (f : Program m) (xs : Fin m → Term n) := Pattern.expr xs (.app f Term.var)

def callOk (f : Program m) {xs : Fin m → Term n} (v : ∀ i, Proof Δ (expression w (xs i))) :
    Proof Δ (expression w (call f xs)) := Pattern.exprProof _ v _

structure Link (Δ : List (Formula n)) (w g x y : Term n) where
  left : Proof Δ (expression w x)
  right : Proof Δ (expression w y)
  row : Row Δ w g (equals x y)

variable (ctx : Proof Δ (envOk w g))
def fixed {a b : Term m} {σ : Fin m → Term n} (v : ∀ i, Proof Δ (expression w (σ i)))
    (h : Proof [] (.eq a b)) : Link Δ w g (Pattern.expr σ a) (Pattern.expr σ b) :=
  ⟨Pattern.exprProof _ v _,Pattern.exprProof _ v _,
   Template.Standard.applyFixed (directValid v) (ClaimCode.Path.fromEnv ctx) h⟩

def same (v : Proof Δ (expression w x)) : Link Δ w g x x :=
  fixed ctx (σ := fun _ : Fin 1 => x) (fun _ => v) (.refl (.var 0))

def chain (p : Link Δ w g x y) (q : Link Δ w g y z) : Link Δ w g x z := by
  let xs := ClaimCode.Matching.headArgs x y z
  have v : ∀ i, Proof Δ (expression w (xs i)) :=
    Fin.cases p.left (Fin.cases p.right (Fin.cases q.right (fun i => Fin.elim0 i)))
  have law : Proof (n := 3) [] (.imp (.eq (.var 0) (.var 1)) (.imp (.eq (.var 1) (.var 2))
      (.eq (.var 0) (.var 2)))) :=
    .impIntro (.impIntro (Proof.eqTrans (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have a := Template.Standard.applyFixed (directValid v) (ClaimCode.Path.fromEnv ctx) law
  have o := equalsOk p.left q.right
  exact ⟨p.left,q.right,_,applyRow ctx o (applyRow ctx (arrowOk (equalsOk q.left q.right) o)
    a.check p.row.check) q.row.check⟩

def swapAt (f : Program m) (xs : Fin m → Term n) (v : ∀ i, Proof Δ (expression w (xs i)))
    (j : Fin m) (p : Link Δ w g (xs j) y) :
    Link Δ w g (call f xs) (call f (fun i => if i = j then y else xs i)) := by
  let xs' := fun i : Fin m => if i = j then y else xs i
  let σ : Fin (m+1) → Term n := Fin.cases y xs
  let a : Fin m → Term (m+1) := fun i => .var i.succ
  let b : Fin m → Term (m+1) := fun i => if i = j then .var 0 else a i
  have va : ∀ i, Proof Δ (expression w (σ i)) := Fin.cases p.right v
  have law : Proof [] (.imp (.eq (a j) (.var 0)) (.eq (.app f a) (.app f b))) := by
    refine .impIntro (Proof.replaceArgs (.refl _) ?_)
    intro i
    by_cases e : i = j
    · subst i
      simp only [b,ite_true]
      exact .logical (.premise .zero)
    · simp only [b,e,ite_false]
      exact .refl _
  have e : Pattern.expr σ (.app f b) = call f xs' := by
    simp only [Pattern.expr,call]
    congr 1
    apply congrArg
    funext i
    by_cases h : i = j <;> simp only [b,xs',h,ite_true,ite_false] <;> rfl
  have u := Pattern.exprProof σ va (.app f b)
  have l := Template.Standard.applyFixed (directValid va) (ClaimCode.Path.fromEnv ctx) law
  have z : Link Δ w g (call f xs) (Pattern.expr σ (.app f b)) :=
    ⟨callOk f v,u,_,applyRow ctx (equalsOk (callOk f v) u) l.check p.row.check⟩
  rw [e] at z
  exact z

def replaceAll (f : Program m) {xs ys : Fin m → Term n} (p : ∀ i, Link Δ w g (xs i) (ys i)) :
    Link Δ w g (call f xs) (call f ys) := by
  let v (k : Nat) := fun i : Fin m => if i.val < k then ys i else xs i
  have ok (k : Nat) (i : Fin m) : Proof Δ (expression w (v k i)) := by
    unfold v
    split
    · exact (p i).right
    · exact (p i).left
  have steps (k : Nat) (le : k ≤ m) : Link Δ w g (call f xs) (call f (v k)) := by
    induction k with
    | zero =>
      have e : v 0 = xs := by funext i; simp [v]
      rw [e]
      exact same ctx (callOk _ (fun i => (p i).left))
    | succ k ih =>
      let j : Fin m := ⟨k,le⟩
      have a : Link Δ w g (v k j) (ys j) := by
        rw [show v k j = xs j by simp [v,j]]
        exact p _
      have b : (fun i => if i = j then ys j else v k i) = v (k+1) := by
        funext i
        by_cases e : i = j
        · subst i; simp [v,j]
        · have ne : i.val ≠ k := fun eq => e (Fin.ext eq)
          simp only [v,e,ite_false,show i.val < k+1 ↔ i.val < k by omega]
      rw [← b]
      exact chain ctx (ih (Nat.le_of_succ_le le)) (swapAt ctx f _ (ok k) j a)
  have e : v m = ys := by funext i; simp [v,i.isLt]
  exact e ▸ steps m (Nat.le_refl _)

def cast (p : Link Δ w g x y) {a b : Term n} (l : Proof Δ (.eq x a)) (r : Proof Δ (.eq y b)) :
    Link Δ w g a b :=
  ⟨moveExpr l.symmEq p.left,moveExpr r.symmEq p.right,p.row.cast (pairMove 1 l r)⟩

def nums (xs : Fin m → Term n) (i : Fin m) := target (xs i)
def result (f : Program m) (xs : Fin m → Term n) :=
  equals (call f (nums xs)) (target (.app f xs))
def Works (f : Program m) := ∀ {n : Nat} {Δ : List (Formula n)} {w g : Term n},
  Proof Δ (envOk w g) → ∀ xs : Fin m → Term n, Link Δ w g (call f (nums xs)) (target (.app f xs))


def numOk (w : Term n) (xs : Fin m → Term n) : ∀ i, Proof Δ (expression w (nums xs i)) :=
  fun _ => numeralOk _ _

def quoteZero {xs : Fin m → Term n} :
    Proof Δ (.eq (target .zero) (Pattern.expr xs .zero)) := by
  let f := program (.zero 0)
  have u := nodeNumeral (Δ := Δ) f 0
  have v := (nodeNumeral (Δ := Δ) 0 (Coding.node f 0)).eqTrans (mapTwo .nodeCode (.refl _) u)
  have e := (nodeNumeral (Δ := Δ) 1 (Coding.node 0 (Coding.node f 0))).eqTrans (mapTwo .nodeCode (.refl _) v)
  exact ClaimCode.Matching.numeralBase.eqTrans e

def zero (m : Nat) : Works (.zero m) := by
  intro n Δ w g ctx xs
  have l := fixed ctx (numOk w xs) (Proof.equation (.zero Term.var))
  exact cast l (.refl _) ((quoteZero (xs := nums xs)).symmEq.eqTrans (mapOne Target.numerals
    (Proof.equation (.zero xs)).symmEq))

def successor : Works .succ := by
  intro n Δ w g ctx xs
  have e : xs = Fin.cases (xs 0) Fin.elim0 := by
    funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  have r := same ctx (callOk .succ (numOk w xs))
  refine cast r (.refl _) ?_
  conv => rhs; rw [e]
  exact (numeralStep _).symmEq

def project (i : Fin m) : Works (.proj i) := by
  intro n Δ w g ctx xs
  exact cast (fixed ctx (numOk w xs) (.equation (.proj i Term.var))) (.refl _)
    (mapOne Target.numerals (Proof.equation (.proj i xs)).symmEq)

def Each (a : Arguments r m) := ∀ {n : Nat} {Δ : List (Formula n)} {w g : Term n},
  Proof Δ (envOk w g) → ∀ (xs : Fin r → Term n) (i : Fin m),
    Link Δ w g (Pattern.expr (nums xs) (argumentTerms Term.var a i)) (target (argumentTerms xs a i))

def compose (f : Program m) (a : Arguments r m) (outer : Works f) (inner : Each a) :
    Works (.comp f a) := by
  intro n Δ w g ctx xs
  have p := fixed ctx (numOk w xs) (Proof.equation (.comp f a Term.var))
  let zs := argumentTerms xs a
  have q := replaceAll ctx f (ys := nums zs) (inner ctx xs)
  exact cast (chain ctx p (chain ctx q (outer ctx zs))) (.refl _)
    (mapOne Target.numerals (Proof.equation (.comp f a xs)).symmEq)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote