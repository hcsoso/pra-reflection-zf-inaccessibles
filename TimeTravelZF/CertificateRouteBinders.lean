import TimeTravelZF.CertificateRoutePeel

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


def underBody (G : Ambient Δ w) (h : Proof Δ (well (.unary .succ w) a)) :=
  G.outer.push h

def takeBoth (G : Ambient Δ w) (ok : Proof Δ (well (.unary .succ (.unary .succ w)) a))
    (ctx : Proof Δ (.eq (G.tail 0) (cons x g)))
    (major : HistoryRow L Δ w (G.tail 0) (envelope a))
    (minor : HistoryRow L Δ (.unary .succ (.unary .succ w))
      (cons a (outerCtx (cons (existsCode a) (outerCtx (G.tail 0))))) bottom) :
    HistoryRow L Δ w (G.tail 0) bottom := by
  let H := underBody G (exOk ok)
  let mid : Row Δ (.unary .succ w) (H.tail 0) (existsCode a) :=
    ⟨_,Assembly.premise (G.outer.valid 0) (exOk ok)⟩
  let sub := HistoryRow.eliminate H ok (.refl _) (mid.history L) minor
  exact HistoryRow.eliminate G (exOk ok) ctx major sub

def scope (G : Ambient Δ w) (h : Proof Δ (well w k)) (e : Proof Δ (well w b))
    (v : Proof Δ (well (.unary .succ (.unary .succ w)) a)) :=
  underBody (underBody (G.push (andOk h e)) (exOk v)) v

def openClaim (G : Ambient Δ (width trial w))
    (key : Proof Δ (well (width trial w) k)) (arg : Proof Δ (expression (width trial w) t))
    (x : Term n) :=
  scope G key (atAddressOk trial arg (ClaimCode.safe w x)) (evidenceOk trial arg x)

def closeClaim (G : Ambient Δ (width trial w))
    (key : Proof Δ (well (width trial w) k)) (arg : Proof Δ (expression (width trial w) t))
    (minor : HistoryRow L Δ (.unary .succ (.unary .succ (width trial w)))
      ((openClaim G key arg x).tail 0) bottom) :
    HistoryRow L Δ (width trial w) (cons (Assembly.conj k (claim trial t x)) (G.tail 0)) bottom := by
  have v := atAddressOk trial arg (ClaimCode.safe w x)
  let H := G.push (andOk key v)
  let row : Row Δ (width trial w) (H.tail 0) (Assembly.conj k (claim trial t x)) :=
    ⟨_,Assembly.premise (G.valid 0) (andOk key v)⟩
  let major := ((Row.right (H.valid 0) v row).history L).cast (peel trial t x)
  exact takeBoth H (evidenceOk trial arg x) (.refl _) major minor

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode