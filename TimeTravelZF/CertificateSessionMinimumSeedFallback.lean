import TimeTravelZF.CertificateSessionMinimumPhysicalChoose

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session Dynamic.Session.MinimumBody
open Opaque (Codes Tail)
open AmbientData (decoder)
open AmbientData.FramePack (readSlot)
open AddressCode (ctxCode)
open Template (HistoryRow)
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
set_option pp.maxSteps 120

def FixedRows (b : Setup) (L : Aux.Ctx) :=
  ∀ F : Pack.Data 33,
    let p := Pack.param b.k b.C F (.numeral (ctxCode L))
    HistoryRow b.scheme.language [] (.unary b.scheme.width p) (.unary b.scheme.context p)
      (b.scheme.result (.numeral (ctxCode L)) p)

def FixedHeads (b : Setup) (L : Aux.Ctx) :=
  ∀ (F : Pack.Data 33) (A : Aux.F), A ∈ L →
    let p := Pack.param b.k b.C F (.numeral (ctxCode L))
    (b.C.seeded 33).AtHead (readSlot 33 b.width p) [] (.numeral (formulaCode A)) p
      (Opaque.source b.session A)

namespace Fallback
variable {S : Slot 2} {D : Session} {m : Nat} {C : Codes} {p : Term 2}

def tail (D : Session) : Aux.Ctx → Tail
  | [] => Opaque.zero
  | A :: L => Opaque.prepend (Opaque.source D A) (tail D L)

def listTerm : Aux.Ctx → Term 2
  | [] => .zero
  | A :: L => cons (.numeral (formulaCode A)) (listTerm L)

def listEq (L : Aux.Ctx) : Proof (n := 2) [] (.eq (listTerm L) (.numeral (ctxCode L))) := by
  match L with
  | [] => exact .refl _
  | A :: L =>
    exact (mapTwo .nodeCode (.refl _) (listEq L)).eqTrans (Assembly.nodeNumeral _ _).symmEq

def tailCode (gt : 3 < S.arity) (lt : Slot.peak GateCode.fallback < S.arity) (L : Aux.Ctx)
    (entries : ∀ A ∈ L, C.AtHead S [] (.numeral (formulaCode A)) p (Opaque.source D A)) :
    C.AtTail S [] (listTerm L) p (tail D L) := by
  match L with
  | [] => exact Codes.base gt lt
  | A :: L =>
    exact Codes.extend gt (entries A List.mem_cons_self)
      (tailCode gt lt L fun B h => entries B (List.mem_cons_of_mem _ h))

/-- This recursion uses the actual restart deductions for the fixed formulas.
    It needs no search bound and checks no arbitrary formula codes. -/
def proveList (h : reserveFor D.k ≤ S.arity) (a table t : Term m) (L : Aux.Ctx) :
    Procedure S [] (claim D a table t (tail D L).view) := by
  have le := Nat.max_le.mp h
  let seed := ((loadCapacity D.k).fits S (Nat.max_le.mp le.1).1).toSeedRoom
  let ret := (returnSpace D.k).fits S (Nat.max_le.mp le.1).2
  let r := uniformRoom (slot := S) (Nat.max_le.mp le.2).1
  match L with
  | [] => exact Legacy.packedNil seed.wide D a table t
  | A :: L =>
    have e := Opaque.ofRestart (D := D) (a := a) (table := table) (t := t) (Δ := [])
      seed.wide ret.fields A (r.link A) (restartEntry seed ret A (r.rows A) (r.resume A))
    exact ((Opaque.step seed.wide D a table t (Opaque.source D A) (tail D L)).impElim e).impElim (proveList h a table t L)

open Opaque.Render (Context)
def assemble (d : Nat) (D : Session) (a table t : Term m) (C : Codes)
    (Λ : HistoryInduction.Language) (p : Term 2) (L : Aux.Ctx)
    (h : reserveFor D.k ≤ d) (gt : 3 < d) (lt : Slot.peak GateCode.fallback < d)
    (entries : ∀ A ∈ L, C.AtHead (readSlot m d p) [] (.numeral (formulaCode A)) p
      (Opaque.source D A)) :
    let P := Context.program d D a table t C Λ
    HistoryRow Λ [] (.unary P.width p) (.unary P.context p) (P.result (.numeral (ctxCode L)) p) := by
  let r := Context.canonical d D a table t (.var 1)
  let s := Context.canonical d D a table t p
  let P := Context.program d D a table t C Λ
  have agree : ∀ z, s.Agreement (r.rename (Scan.slots z p)) := by
    intro z
    rw [show r.rename (Scan.slots z p) = s from Context.canonicalRename d D a table t z p]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let F := r.frame s C (decoder m) Λ gt (AmbientData.FramePack.good (Δ := []) m d p) rfl agree
  let pr := proveList (D := D) (S := readSlot m d p) h a table t L
  let row := ((Template.Row.history (pr.run F.valid F.env F.G) Λ).context F.ctx).cast
    (F.claimEq (tailCode gt lt L entries))
  exact row.cast (mapTwo P.claim (listEq L) (.refl p))

end Fallback

def fixedRows {b : Setup} {L : Aux.Ctx} (h : reserveFor b.k ≤ b.reserve)
    (heads : b.FixedHeads L) : b.FixedRows L := by
  intro F
  have r := Physical.required b.k b.C b.ports b.z (fun _ => .zero) .zero b.space
  exact Fallback.assemble b.width b.session (.var (n := 33) 2) (.var 1) (.var 0) (b.C.seeded 33)
    (Inaccessible.Induction.language b.k) _ L (Nat.le_trans h b.reserved)
    (Nat.lt_trans (by decide : 3 < 7) r.wide) r.fallback (heads F)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
