import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupLink
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

variable {v : Fin m → Term n}

def via (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (v i))) {P Q : Formula m}
    (h : Row Δ w g (Pattern.form (direct v) (.imp P Q))) (p : Row Δ w g (Pattern.form (direct v) P)) :
    Row Δ w g (Pattern.form (direct v) Q) :=
  ⟨_,applyRow ctx (Pattern.formProof (directValid ok).valid Q) h.check p.check⟩

def liftTwo (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (v i))) {P Q R : Formula m}
    (h : Proof [] (.imp P (.imp Q R))) (p : Row Δ w g (Pattern.form (direct v) P))
    (q : Row Δ w g (Pattern.form (direct v) Q)) : Row Δ w g (Pattern.form (direct v) R) :=
  via ctx ok (via ctx ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) h) p) q

def liftThree (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (v i))) {P Q R S : Formula m}
    (h : Proof [] (.imp P (.imp Q (.imp R S)))) (p : Row Δ w g (Pattern.form (direct v) P))
    (q : Row Δ w g (Pattern.form (direct v) Q)) (r : Row Δ w g (Pattern.form (direct v) R)) :
    Row Δ w g (Pattern.form (direct v) S) :=
  via ctx ok (liftTwo ctx ok h p q) r

variable {z : Fin m → Term 2}
variable (env : Proof Γ (envOk W G)) (sym : Proof Γ (symbolOk (.numeral 3) U))
variable (ok : ∀ i, Proof Γ (expression W (z i)))

def pos (z : Fin m → Term 2) (a c : Term m) := Pattern.form (direct z) (present c a)
def neg (z : Fin m → Term 2) (a c : Term m) := pos z (tagTerm 8 a) c

include env sym ok in
def terminal (a b c : Term m) (l : Row Γ W G (pos z a c)) (r : Row Γ W G (pos z b c))
    (no : Row Γ W G (neg z (joinCode 9 a b) c)) :
    Row Γ W G (Layers.readAt U z (TreeScan.terminal a b c) c) := by
  have h : Proof [] (.imp (present c a) (.imp (present c b) (.imp (present c (tagTerm 8 (joinCode 9 a b)))
      (provesAt Rise.emptyScanner (TreeScan.terminal a b c) c)))) :=
    .impIntro (.impIntro (.impIntro (terminalIntro (Reader.splitPath (.zero 3))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero)))))
  let f := liftThree env ok h l r no
  exact Rise.move env sym (Pattern.exprProof z ok _) (Pattern.exprProof z ok _)
    ((congrArg (Row Γ W G) (Layers.fixedEq z _ _)).mpr f)

include env ok in
def tail (a b c : Term m) (h : Row Γ W G (pos z a c)) : Row Γ W G (pos z a (push b c)) := by
  have t : Proof [] (.imp (present c a) (present (push b c) a)) :=
    .impIntro (presentTail _ (.logical (.premise .zero)))
  exact via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) t) h

include env ok in
def head (a c : Term m) : Row Γ W G (pos z a (push a c)) :=
  Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) (presentHead a c)

include env sym ok in
def link (a b c t : Term m)
    (yes : Row Γ W G (pos z a c)) (no : Row Γ W G (neg z (joinCode 9 a b) c))
    (sub : Row Γ W G (Layers.readAt U z t (deniedCtx b c))) :
    Row Γ W G (Layers.readAt U z (Assemble.withTail a b c t) c) :=
  Layers.cut env sym ok b c _ t (terminal env sym ok a b (push b c)
    (tail env ok a b c yes) (head env ok b c) (tail env ok _ b c no)) sub

include env sym ok in
def base (a b x c : Term m)
    (ha : Row Γ W G (pos z a c)) (hb : Row Γ W G (pos z b c)) (hx : Row Γ W G (pos z x c))
    (no : Row Γ W G (neg z (joinCode 9 a (joinCode 9 b x)) c)) :
    Row Γ W G (Layers.readAt U z (GroupCode.base a b x c) c) :=
  link env sym ok a (joinCode 9 b x) c _ ha no (terminal env sym ok b x _
    (tail env ok _ _ c hb) (tail env ok _ _ c hx) (head env ok _ c))

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
