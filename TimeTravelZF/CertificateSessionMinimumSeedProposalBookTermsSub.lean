import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsAvailable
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
open Inaccessible.Induction.Transfer (Book variableRead variableGive)
open Inaccessible.Induction.Transfer.Index (Idx entry)
open Opening.Specialize (Support numberStep objectStep applyTree start beginBook)
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Aux Aux.Replay
open NumberLift (canonical)
open Shape (Arg wrap allowed goalCode code realize trivialEnv recipe chain derive zeroRead repAt)
open Elevate (tagMap joinMap)
open Aux.Rows (represents)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete)

open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
open TreeScan.Rename (extend)
def envSub (σ : Fin n → Term m) (v : Nat → Term n) := fun i => (v i).subst σ

theorem pushSub (σ : Fin n → Term m) (v : Nat → Term n) (t : Term n) :
    envSub σ (ZF.push t v) = ZF.push (t.subst σ) (envSub σ v) := by
  funext i
  cases i <;> rfl

theorem extendSub (σ : Fin n → Term m) (v : Nat → Term n) :
    envSub σ (extend v) = extend (envSub σ v) := by
  funext i
  cases i <;> simp only [envSub,Rename.extend,ZF.push,Term.subst_unary,Term.subst_zero]

theorem numeralSub (σ : Fin n → Term m) : envSub σ Term.numeral = Term.numeral := by
  funext i
  exact numberSubst σ i

theorem trivialSub (σ : Fin n → Term m) : envSub σ trivialEnv = trivialEnv := by
  funext i
  simp only [envSub,trivialEnv,tagTerm,Term.subst_binary,numberSubst]

theorem realizeSub (σ : Fin n → Term m) (v : Nat → Term n) (d : Nat) (t : Num) :
    (realize v d t).subst σ = realize (envSub σ v) d t := by
  induction t with
  | var i =>
    unfold realize Shape.slot
    split <;> simp only [envSub,tagTerm,Numerals.raised,Numerals.act,Ternary.run,
      Term.subst_binary,Term.subst_ternary,Term.subst_zero,numberSubst]
  | zero => simp only [realize,tagTerm,Term.subst_binary,Term.subst_zero,numberSubst]
  | succ t ih => simp only [realize,tagTerm,Term.subst_binary,numberSubst,ih]
  | add t u l r | mul t u l r => simp only [realize,joinCode,tagTerm,Term.subst_binary,numberSubst,l,r]

theorem codeSub (σ : Fin n → Term m) (v ρ : Nat → Term n) (d : Nat) (A : F) :
    (Shape.code v (realize ρ) d A).subst σ =
      Shape.code (envSub σ v) (realize (envSub σ ρ)) d A := by
  induction A generalizing v d <;>
    simp only [Shape.code,joinCode,targetJoin,tagTerm,Term.subst_binary,numberSubst,realizeSub,
      *,extendSub] <;> rfl

def argSubst (σ : Fin n → Term m) : Arg n → Arg m
  | .object t => .object (t.subst σ)
  | .number t => .number (t.subst σ)

theorem wrapSub (σ : Fin n → Term m) (A : F) (xs : List (Arg n)) :
    Shape.wrap A (xs.map (argSubst σ)) = Shape.wrap A xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.map_cons,argSubst,Shape.wrap,ih]

theorem applySub (σ : Fin n → Term m) (j : Nat) (a w b g l : Term n) :
    (applyTree j a w b g l).subst σ =
      applyTree j (a.subst σ) (w.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [applyTree,Opening.Specialize.useTree,Opening.Specialize.openAt,cutTree,keepTree,clashTree,
    AddressCode.one,AddressCode.cell,AddressCode.label,AddressCode.pair,AddressCode.quoted,AddressCode.pack,
    AddressCode.app,AddressCode.nil,cons,tagTerm,deny,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem chainSub (σ : Fin n → Term m) (A : F) (g : Term n) (v ρ : Nat → Term n) (l : Term n)
    (xs : List (Arg n)) :
    (chain A g v ρ l xs).subst σ = chain A (g.subst σ) (envSub σ v) (envSub σ ρ) (l.subst σ)
      (xs.map (argSubst σ)) := by
  induction xs generalizing v ρ l with
  | nil => rfl
  | cons x xs ih => cases x <;>
      simp only [List.map_cons,argSubst,chain,ih,applySub,codeSub,extendSub,pushSub,wrapSub,
        Consistency.num,Term.subst_unary,Term.subst_binary,Term.subst_zero]

theorem beginSub (σ : Fin n → Term m) (b : Book) (g : Term n) :
    (beginAt b g).subst σ = beginAt b (g.subst σ) := by
  simp only [beginAt,addr,keepTree,AddressCode.one,AddressCode.cell,AddressCode.label,AddressCode.pair,
    AddressCode.pack,AddressCode.app,AddressCode.nil,cons,Term.subst_binary,Term.subst_zero,numberSubst]

theorem buildSub (σ : Fin n → Term m) (b : Book) (A : F) (g : Term n) (xs : List (Arg n)) :
    (build b A g xs).subst σ = build b A (g.subst σ) (xs.map (argSubst σ)) := by
  simp only [build,chainSub,beginSub,trivialSub,numeralSub]

theorem recipeSub (σ : Fin n → Term m) (j : Idx) (A : F) (g : Term n) (xs : List (Arg n)) :
    (recipe j A g xs).subst σ = recipe j A (g.subst σ) (xs.map (argSubst σ)) :=
  buildSub σ (entry j) A g xs

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
