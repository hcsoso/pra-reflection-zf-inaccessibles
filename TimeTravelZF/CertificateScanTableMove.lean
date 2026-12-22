import TimeTravelZF.CertificateScanTableLift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

namespace Lift
variable {u v : Term n}

def schema (p : Program 3) : Formula 5 :=
  monotone p (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def move {p : Program 3} (space : Space slot) (pf : Proof [] (schema p))
    (bound : Slot.formulaPeak (schema p) < slot.arity) (a b : Program 3)
    (hit : Procedure slot Δ (TreeScan.enabled p q x g)) :
    Procedure slot Δ (TreeScan.enabled p (overlay (overlay q a) b) x g) := by
  let t := overlay (overlay q a) b
  let l := TreeScan.lhs x
  let r := TreeScan.rhs x
  let σ : Fin 5 → Term n := Fin.cases x (Fin.cases (.unary (TreeScan.scan q) l)
    (input (.unary (TreeScan.scan q) r) (.unary (TreeScan.scan t) l) (.unary (TreeScan.scan t) r)))
  have law : Procedure slot Δ ((schema p).subst σ) := .fixed σ pf bound
  simp only [schema,monotone,rises,Formula.subst,Term.subst_ternary,Term.subst_one,Term.subst] at law
  have out := ((law.impElim (transfer space q a b l)).impElim (transfer space q a b r)).impElim hit.conjRight
  exact join space.wide hit.conjLeft out

def pull {p : Program 3} (space : Space slot) (pf : Proof [] (schema p))
    (bound : Slot.formulaPeak (schema p) < slot.arity) (a b : Program 3)
    (off : Procedure slot Δ (TreeScan.enabled p (overlay (overlay q a) b) x g).neg) :
    Procedure slot Δ (TreeScan.enabled p q x g).neg :=
  .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
    (move space pf bound a b (.logical (.premise .zero)))))) off

structure Width (s : Slot 2) : Prop where
  cutOk : Slot.formulaPeak (schema cutRule) < s.arity
  keepOk : Slot.formulaPeak (schema (TreeScan.Keep.rule 2)) < s.arity
  witnessOk : Slot.formulaPeak (schema witnessRule) < s.arity
  unpackOk : Slot.formulaPeak (schema unpackRule) < s.arity

end Lift

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
