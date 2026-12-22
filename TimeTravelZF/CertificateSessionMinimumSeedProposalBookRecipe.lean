import TimeTravelZF.CertificateSessionMinimumSeedProposalBookEnv
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentShapeFixed
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)


open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)
open TreeScan.Rename (extend)
namespace Shape


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
open Numerals (raised)
variable {ρ : Nat → Term n} {t u : Term n}


open Opening.Specialize (Support numberStep objectStep applyTree start beginBook)
open Inaccessible.Induction.Transfer.Index (Idx entry)
variable {σ : Nat → Term n}
def plugObject (A : F) (σ : Nat → Term n) (η : Nat → Num → Term n) (t : Term n) :
    Proof Δ (.eq (TreeScan.Inst.result (code (TreeScan.Rename.extend σ) η 0 A) t)
      (code (ZF.push t σ) η 0 A)) := by
  refine specialize A η 0 t _ _ ?_
  intro j
  cases j with
  | zero => exact zeroSlot _
  | succ j => exact succSlot _ _

def rootCode (A : F) :
    Proof Δ (.eq (code Term.numeral (realize trivialEnv) 0 A) (.numeral (formulaCode A))) := by
  have v := Assembly.ground (Δ := Δ) (Source.Quote.form A) 0 0
  rw [Source.Quote.eval_form] at v
  exact (codeId _ _ _).symmEq.eqTrans ((atLiteral _ _).symmEq.eqTrans v)

inductive Arg (n : Nat) where
  | number (x : Term n)
  | object (x : Term n)

def wrap (A : F) : List (Arg n) → F
  | [] => A
  | .number _ :: xs => .exN (wrap A xs)
  | .object _ :: xs => .ex (wrap A xs)

def allowed (Δ : List (Formula n)) : List (Arg n) → Type
  | [] => Unit
  | .number t :: xs => Proof Δ (NumberLift.term t) × allowed Δ xs
  | .object _ :: xs => allowed Δ xs

def goalCode (A : F) (σ ρ : Nat → Term n) : List (Arg n) → Term n
  | [] => code σ (realize ρ) 0 A
  | .number t :: xs => goalCode A σ (ZF.push t ρ) xs
  | .object t :: xs => goalCode A (ZF.push t σ) ρ xs

def chain (A : F) (g : Term n) (σ ρ : Nat → Term n) (l : Term n) : List (Arg n) → Term n
  | [] => l
  | .number t :: xs =>
    let a := code σ (realize ρ) 1 (wrap A xs)
    let b := code σ (realize (ZF.push t ρ)) 0 (wrap A xs)
    chain A g σ (ZF.push t ρ) (applyTree 9 a (Consistency.num t) b g l) xs
  | .object t :: xs =>
    let a := code (TreeScan.Rename.extend σ) (realize ρ) 0 (wrap A xs)
    let b := code (ZF.push t σ) (realize ρ) 0 (wrap A xs)
    chain A g (ZF.push t σ) ρ (applyTree 7 a (.unary SourceProgram.literal t) b g l) xs

variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete)
include S T in
def certify {ρ : Nat → Term n} {l : Term n} (A : F) (cg : Proof Δ (canonical g)) (σ : Nat → Term n) (h : Regular Δ ρ)
    (xs : List (Arg n)) (ok : allowed Δ xs)
    (src : Proof Δ (proofAt P z (cons (code σ (realize ρ) 0 (wrap A xs)) g) l)) :
    Proof Δ (proofAt P z (cons (goalCode A σ ρ xs) g) (chain A g σ ρ l xs)) := by
  match xs with
  | [] => exact src
  | .number t :: xs =>
    have next := addReg h ok.1
    exact certify A cg σ next xs ok.2 (numberStep S T cg ok.1
      (fixed _ _ _ _ (regular h)) (fixed _ _ _ _ (regular next))
      (codeMove t h σ 0 (wrap A xs)) src)
  | .object t :: xs =>
    exact certify A cg (ZF.push t σ) h xs ok (objectStep S T t cg
      (fixed _ _ _ _ (regular h)) (fixed _ _ _ _ (regular h))
      (plugObject (wrap A xs) σ (realize ρ) t) src)
termination_by structural xs

def recipe (j : Idx) (A : F) (g : Term n) (xs : List (Arg n)) :=
  chain A g Term.numeral trivialEnv (beginBook j g) xs

include S T in
def derive (books : Books P) (j : Idx) (A : F) (xs : List (Arg n)) (e : (entry j).bad = wrap A xs)
    (z : Term n) (cg : Proof Δ (canonical g)) (ok : allowed Δ xs) :
    Proof Δ (proofAt P z (cons (goalCode A Term.numeral trivialEnv xs) g) (recipe j A g xs)) := by
  have src := start (Δ := Δ) S books j z g
  rw [e] at src
  exact certify S T A cg _ reg xs ok
    (proofMap (mapTwo .nodeCode (rootCode _) (.refl _)) (.refl _) src)

end Shape
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
