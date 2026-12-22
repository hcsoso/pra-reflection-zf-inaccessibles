import TimeTravelZF.CertificateSessionHistoryStartChannels

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Arithmetic.Certificate
open ScannerCode (fixedP)
open Pattern (eval numeralEval)
open Slot (Ports)
open History.Generate
variable {n : Nat} {slot : Slot 2} {Δ : List (Formula n)}
set_option maxHeartbeats 360000

namespace Session
namespace PhysicalLaunch


variable {Ξ : List (Formula 2)} {S T : Slot 2} {x : Term 2} {r : Program 3}

structure PackRoom (S : Slot 2) : Prop where
  wide : 7 < S.arity
  fst : Slot.peak first < S.arity
  snd : Slot.peak second < S.arity
  last : Slot.peak third < S.arity
  args : Slot.peak arguments < S.arity

theorem fixedRoom (w : 7 < S.arity) : PackRoom S where
  wide := w
  fst := Nat.lt_of_lt_of_le (by decide : Slot.peak first < 8) w
  snd := Nat.lt_of_lt_of_le (by decide : Slot.peak second < 8) w
  last := Nat.lt_of_lt_of_le (by decide : Slot.peak third < 8) w
  args := Nat.lt_of_lt_of_le (by decide : Slot.peak arguments < 8) w

def packCapacity : Capacity PackRoom := by derive_capacity

theorem PackRoom.base (h : PackRoom S) : 3 < S.arity := Nat.lt_trans (by decide) h.wide

def packCompiled (h : PackRoom T) (a : Slot.compiled T Ξ x r) :
    Slot.compiled T Ξ (packCode x) (pack r) :=
  Slot.compiled.three h.base a (Slot.compiled.fixed first h.fst) (Slot.compiled.fixed second h.snd) (Slot.compiled.fixed third h.last)

def unpackCompiled (h : PackRoom T) (ok : T.Good Ξ) (a : Slot.compiled T Ξ x r) :
    Slot.compiled T Ξ (unpackCode x) (unpack (pack r)) := by
  have e : Proof Ξ (.eq (packCode x) (T.code (pack r))) := packCompiled h a
  have valid := (mapTwo Symbol.valid e (.refl _)).eqTrans (Slot.valid ok (pack r))
  have key : Slot.compiled T Ξ (RootCode.gate (packCode x)) (pack r) :=
    (RootCode.yes _ _ valid).eqTrans e
  exact Slot.compiled.one h.base key (Slot.compiled.fixed arguments h.args)

def ticketCompiled (h : PackRoom S) (key : S.unarySymbols 7 = packCode x) :
    Slot.compiled S Ξ (unpackCode x) (dispatch S.arity h.wide) := by
  have e : Slot.compiled S Ξ (RootCode.gate (packCode x)) (ticketMark S.arity h.wide) := by
    unfold Slot.compiled ticketMark
    rw [Slot.markCode,← key]
    exact .refl _
  exact Slot.compiled.one h.base e (Slot.compiled.fixed arguments h.args)

def replyCompiled (h : PackRoom S) (key : S.unarySymbols 8 = packCode x) :
    Slot.compiled S Ξ (unpackCode x) (continuation S.arity h.wide) := by
  have e : Slot.compiled S Ξ (RootCode.gate (packCode x)) (replyMark S.arity h.wide) := by
    unfold Slot.compiled replyMark
    rw [Slot.markCode,← key]
    exact .refl _
  exact Slot.compiled.one h.base e (Slot.compiled.fixed arguments h.args)

def ticketBinding (h : PackRoom S) (key : S.unarySymbols 7 = packCode x)
    (b : PackRoom T) (ok : T.Good Ξ) (a : Slot.compiled T Ξ x r) :
    Proof Ξ (.eq (S.code (dispatch S.arity h.wide)) (T.code (unpack (pack r)))) :=
  Proof.eqTrans (Proof.symmEq (ticketCompiled h key)) (unpackCompiled b ok a)

def replyBinding (h : PackRoom S) (key : S.unarySymbols 8 = packCode x)
    (b : PackRoom T) (ok : T.Good Ξ) (a : Slot.compiled T Ξ x r) :
    Proof Ξ (.eq (S.code (continuation S.arity h.wide)) (T.code (unpack (pack r)))) :=
  Proof.eqTrans (Proof.symmEq (replyCompiled h key)) (unpackCompiled b ok a)

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
