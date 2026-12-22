import TimeTravelZF.CertificateSessionMinimumSeedProposalBookWitness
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


namespace Shell
open Shape.Compare.Local (has)
open Shape.Compare
variable {c : Term n}

def same (g : Term n) : Proof Δ (Travel.sub (C g) (C g)) :=
  (Travel.diagonalLaw.prove Travel.diagonalRules (C g) .zero .zero).conjLeft
def extend (a : Term n) (r : Proof Δ (Travel.sub (C g) (C b))) :
    Proof Δ (Travel.sub (C g) (C (cons a b))) :=
  (mapTwo Lists.included (.refl _) (Opening.push _ _)).eqTrans (Travel.weaken _ r)
def add (h : Proof Δ (has g a)) (r : Proof Δ (Travel.sub (C b) (C g))) :
    Proof Δ (Travel.sub (C (cons a b)) (C g)) :=
  (mapTwo Lists.included (Opening.push _ _) (.refl _)).eqTrans
    (Travel.subCons (Archive.Links.memberBridge h) r)

macro "shelf_hit" : tactic =>
  `(tactic| (repeat' first | exact Local.head _ _ | apply Local.tail))
macro "shelf_sub" : tactic =>
  `(tactic| (repeat' first | exact same _ | (apply add; · shelf_hit) | apply extend))

variable (S : Opening.Supports .number P NumberLift.check)

def inner (a b c : Term n) := targetJoin a (targetJoin b c)
def linkRead (a b c x y g l r u : Term n) :=
  let f := inner a b c
  let h := cons f g
  let h₁ := cons a (cons (targetJoin b c) h)
  let h₂ := cons b (cons c h₁)
  let h₃ := cons y h₂
  AddressCode.unpack a (targetJoin b c) h (AddressCode.unpack b c h₁
    (cutTree y h₂ (cutTree x h₃
      (keepTree (cons x (cons y (cons c g))) (cons x h₃) u)
      (keepTree (cons a (cons (deny x) g)) (cons (deny x) h₃) l))
      (keepTree (cons b (cons (deny y) g)) (cons (deny y) h₂) r)))

include S in
def read (p : Proof Δ (proofAt P z (cons a (cons (deny x) g)) l))
    (q : Proof Δ (proofAt P z (cons b (cons (deny y) g)) r))
    (w : Proof Δ (proofAt P z (cons x (cons y (cons c g))) u)) :
    Proof Δ (proofAt P z (cons (inner a b c) g) (linkRead a b c x y g l r u)) := by
  refine unpack S (memTransport (.refl _) (Opening.both _ _).symmEq (Local.head _ _))
    (unpack S (memTransport (.refl _) (Opening.both _ _).symmEq (Local.tail _ (Local.head _ _)))
      (cut S (cut S (keep S ?_ w) (keep S ?_ p)) (keep S ?_ q)))
  all_goals shelf_sub

def linkGive (a b c x y g l r u : Term n) :=
  let h := cons (deny (inner a b c)) (cons x (cons y g))
  let h₁ := cons (deny (targetJoin b c)) h
  Descend.fork a (targetJoin b c) h
    (keepTree (cons x (cons (deny a) g)) (cons (deny a) h) l)
    (Descend.fork b c h₁
      (keepTree (cons y (cons (deny b) g)) (cons (deny b) h₁) r)
      (keepTree (cons x (cons y (cons (deny c) g))) (cons (deny c) h₁) u))

include S in
def give (p : Proof Δ (proofAt P z (cons x (cons (deny a) g)) l))
    (q : Proof Δ (proofAt P z (cons y (cons (deny b) g)) r))
    (w : Proof Δ (proofAt P z (cons x (cons y (cons (deny c) g))) u)) :
    Proof Δ (proofAt P z (cons (deny (inner a b c)) (cons x (cons y g))) (linkGive a b c x y g l r u)) := by
  refine fork S (Local.noPair (Local.head _ _))
    (keep S ?_ p) (fork S (Local.noPair (Local.head _ _)) (keep S ?_ q) (keep S ?_ w))
  all_goals shelf_sub
end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
