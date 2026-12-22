import TimeTravelZF.CertificateSessionMinimumContextTicketPrefix
import TimeTravelZF.CertificateGround

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open Uniform.Fields.SeedScanner.Safe
open SourceProgram.Checked
open MinimumFold (Search)
variable {n m : Nat} {Δ : List (Formula n)} {w g x y a b r c : Term n}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000



open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open TreeScan.Travel (cat)
open AddressCode (ctxCode)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PhysicalLaunch.FirstIssues.LeastStep.TicketGate
variable {u : Term 1} {S : Slot 2} {p q : Program 1} {z : Term n}
variable {L : List Aux.F} {A : Aux.F}

def Generates (u : Term 1) :=
  ∀ A, Pattern.eval (Descend.single (formulaCode A)) u = program (Minimum.Gate.code A)

def literal (hu : Generates u) (L : List Aux.F) (c : Term n) :
    Proof Δ (.eq ((Search.legacy u).guarded.symbol (.numeral (ctxCode L)) c)
      (.numeral (program (GateCode.chain L)))) := by
  have h := Assembly.ground (Δ := Δ) (Search.legacy u).guarded.machine (ctxCode L) 0
  rw [Search.legacyEq hu] at h
  have zero : Proof Δ (.eq (.unary (.zero 1) c) .zero) := .equation (.zero _)
  exact ((Search.legacyReads u (.zero 1)).atSeed (.numeral (ctxCode L)) zero).eqTrans h

def render {Ξ : List (Formula 2)} {a : Term 2}
    (gt : 3 < S.arity) (h : S.compiled Ξ a p)
    (σ : Pattern.Slots 2 n) (z : Term n) :
    Proof Ξ (.eq (accepts a (S.expr (σ 0) z))
      (S.form σ (.eq (.unary p z) .one))) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode h (.refl _))))
    (S.staticTerm (assign (S.expr (σ 0) z)) .one (Nat.lt_of_lt_of_le (by decide) gt))

def relay (gt : 3 < S.arity)
    (eq : ∀ {Ξ}, S.Good Ξ → Proof Ξ (.eq (S.code p) (S.code q)))
    (h : Procedure S Δ (.eq (.unary p z) .one)) :
    Procedure S Δ (.eq (.unary q z) .one) where
  run {Ξ w σ} ok v G := by
    have l := render (Ξ := Ξ) (p := p) gt (a := S.code p) (.refl _) σ z
    have r := render (p := q) gt (a := S.code p) (eq ok) σ z
    exact (h.run ok v G).cast (l.symmEq.eqTrans r)

def passList {xs b : Term 2} (hu : Generates u) (gt : 3 < S.arity)
    (cap : Slot.peak (GateCode.chain L) < S.arity)
    (code : S.code q = RootCode.gate (lookup u (cat xs (.numeral (ctxCode L))) b))
    (mem : A ∈ L)
    (seen : Procedure S Δ (.eq (.unary (Minimum.Gate.code A) z) .one)) :
    Procedure S Δ (.eq (.unary q z) .one) where
  run {Ξ w σ} ok v G := by
    have prev := (inChain gt mem seen).run ok v G
    let r := S.expr (σ 0) z
    have hr := S.exprOk ok _ (v.valid 0) z
    have ctx := (S.stack ok v G Δ).valid 0
    rw [S.stackEq] at ctx
    have l := render (Ξ := Ξ) gt (Slot.compiled.fixed (slot := S) (GateCode.chain L) cap) σ z
    have base := prev.cast (l.symmEq.eqTrans (move (literal hu L b).symmEq (.refl r)))
    have all := Prefix.prepend u xs (.numeral (ctxCode L)) b ctx hr base
    have qcode : S.compiled Ξ (lookup u (cat xs (.numeral (ctxCode L))) b) q := by
      unfold Slot.compiled
      rw [code]
      exact ((Search.legacy u).strip _ _).symmEq
    exact all.cast (render gt qcode σ z)

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
