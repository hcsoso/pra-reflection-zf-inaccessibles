import TimeTravelZF.CertificatePackedGuard
import TimeTravelZF.CertificateCeilingAccount

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

open AnswerCode (head rest)
open AnswerCode.Route.Enumeration (extent position)
open AnswerCode.Route.Plan (catalogue sizeOfList)
open Admission.Verify.Ceiling (physicalAt)
open Script.Scan (nonzeroTerm scopeValue)
variable {k : Nat} {v : Fin 23 → Term n}

open AnswerCode.Route.Service (source rootWidth)
open AnswerCode.Route.Service.Site.Trip.Issued (Account)
variable {Ξ : List (Formula 2)} {w g input atom pos tuple arity : Term 2}
variable {bankArgs : Fin 8 → Term 2} {tailArgs : Fin 7 → Term 2}

structure Facts (Ξ : List (Formula 2)) (k : Nat) (w g input : Term 2) (bankArgs : Fin 8 → Term 2)
    (atom pos : Term 2) (tailArgs : Fin 7 → Term 2) (tuple arity : Term 2) where
  rootOk : Proof Ξ (Uniform.admissible rootWidth source)
  base : Proof Ξ (envOk w g)
  account : Account Ξ k w input bankArgs (tailArgs 1) (tailArgs 2)
  tailOk : ∀ j, Proof Ξ (expression w (tailArgs j))
  tupleOk : Proof Ξ (expression w tuple)
  scope : Proof Ξ (Bounds.inForm arity atom)
  located : Proof Ξ (AnswerCode.Route.Enumeration.position (catalogue source) pos atom)

def Facts.check (u : Facts Ξ k w g input bankArgs atom pos tailArgs tuple arity) :
    Proof Ξ (guard k (layout (.var 0) atom w g input pos tuple arity bankArgs tailArgs)) := by
  unfold guard
  rw [bankLayout,tailLayout]
  have h : Proof Ξ (.eq (bankArgs 0) (header k (.var 0) input)) := by
    rw [headerAt]
    exact u.account.header.aligned
  exact .conjIntro u.rootOk (.conjIntro u.base (.conjIntro u.account.header.valid
    (.conjIntro h (.conjIntro (collect bankArgs u.account.valid)
      (.conjIntro (collect tailArgs u.tailOk) (.conjIntro u.tupleOk (.conjIntro u.scope u.located)))))))

def facts {u : Fin 23 → Term 2} (root : Proof Ξ (.eq (.var 0) (u 0)))
    (h : Proof Ξ (guard k u)) :
    Facts Ξ k (u 2) (u 3) (u 4) (bank u) (u 1) (u 5) (tail u) (u 6) (u 7) := by
  let r : Fin 23 → Term 2 := Fin.cases (.var 0) (fun i => u i.succ)
  have e : Equal Ξ u r := fun i => Fin.cases root.symmEq (fun j => .refl _) i
  have p := transfer e h
  have a := p.conjRight.conjRight
  have b := a.conjRight.conjRight
  have c := b.conjRight.conjRight
  have eq : Proof Ξ (.eq (bank u 0) (header k (.var 0) (u 4))) := a.conjRight.conjLeft
  rw [headerAt] at eq
  have beq : bank r = bank u := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))) j
  have teq : tail r = tail u := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))) j
  have vb : Proof Ξ (expressions (u 2) (bank r)) := b.conjLeft
  have vt : Proof Ξ (expressions (u 2) (tail r)) := b.conjRight.conjLeft
  rw [beq] at vb
  rw [teq] at vt
  have v := extract (bank u) (w := u 2) vb
  have t := extract (tail u) (w := u 2) vt
  exact ⟨p.conjLeft,p.conjRight.conjLeft,⟨⟨a.conjLeft,eq⟩,v,t 1,t 2⟩,t,c.conjLeft,
    c.conjRight.conjLeft,c.conjRight.conjRight⟩

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold