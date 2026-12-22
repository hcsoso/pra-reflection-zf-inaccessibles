import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineTransport
import TimeTravelZF.CertificateSessionMinimumSeedSwitchCompiled

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite
open Template (Row)
open Safe
open Transfer
set_option maxRecDepth 9000
set_option maxHeartbeats 400000

namespace Engines
variable (E : Engines) {Γ : List (Formula 2)} {w g a b c N e i : Term 2}

/-- Put the selected rule at the head of the prefix of length i+1, then
    extend it by exactly the number of remaining rules. -/
def includeItem (q : Program 3) (ctx : Proof Γ (envOk w g))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c))
    (lt : Proof Γ (Internal.lower N (.unary .succ i)))
    (item : Row Γ w g (hit (E.item N e i) a b c)) :
    Row Γ w g (hit (E.value q N N e) a b c) := by
  let j := Term.unary .succ i
  let l := Term.binary .sub N j
  have step := eitherAt false ctx (RootCode.guardThreeOk (.ternary E.trigger N e i))
    (E.valid q i N e) ha hb hc item
  let start := step.cast (Bundle.mapHit (E.nextEq q i N e).symmEq (.refl _) (.refl _) (.refl _))
  let final := Lift.extendAt E q l ctx ha hb hc start
  have len : Proof Γ (.eq (.binary .add l j) N) := (addComm l j).eqTrans lt
  have eq := mapThree (E.build q) len (.refl N) (.refl e)
  exact final.cast (Bundle.mapHit eq (.refl _) (.refl _) (.refl _))

def chooseItem (k : Nat) (u : Term 2) (ctx : Proof Γ (envOk w g))
    (ha : Proof Γ (expression w a)) (nz : Row Γ w g (live a))
    (lt : Proof Γ (Internal.lower (.var 0) (.unary .succ i)))
    (item : Row Γ w g (hit (E.item (.var 0) (.var 1) i) a
      (probe (E.inner k u) (left a)) (probe (E.inner k u) (right a)))) :
    Row Γ w g (chosen (E.inner k u) a) := by
  have h := E.innerValid (Γ := Γ) k u
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => a) (fun _ => ha) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => a) (fun _ => ha) (TreeScan.rhs (.var 0)))
  have full := E.includeItem (Specialize.extra k) ctx ha l r lt item
  exact accept ctx h ha nz (E.menuReader k u ctx ha l r full)

open DynamicSite (Bound wide price)
variable {s t : DynamicSite} {S : Slot 2}

/-- A single successful opcode-9 test, compiled with the same three
    channels as the callback, suffices for the scanner at this node. -/
def dynamicRead (k : Nat) (u : Term 2) (ctx : Proof Γ (envOk w g))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b))
    (nz : Row Γ w g (live a)) (same : Row Γ w g (Safe.context a b))
    (lt : Proof Γ (Internal.lower (.var 0) (.unary .succ i)))
    (space : DynamicSite.price.width ≤ S.arity) (channels : Bound S Γ s t (.var 0) (.var 1) i)
    (item : let Q := (s.engines wide).inner k u
      Row Γ w g (S.form (ClaimCode.Path.ArithmeticRead.direct
        (args3 a (probe Q (left a)) (probe Q (right a)))) (.eq (.app t.test Term.var) .one))) :
    Row Γ w g (reads ((s.engines wide).inner k u) a b) := by
  let Q := (s.engines wide).inner k u
  let gt := Nat.lt_of_lt_of_le wide space
  have eq := align (a := a) (b := probe Q (left a)) (c := probe Q (right a)) gt
    (channels.trigger space)
  let ok := (s.engines wide).chooseItem k u ctx ha nz lt (item.cast eq.symmEq)
  exact enter ctx ((s.engines wide).innerValid k u) ha hb same ok

end Engines
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
