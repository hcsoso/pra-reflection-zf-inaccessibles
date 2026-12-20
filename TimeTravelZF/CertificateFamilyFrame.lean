import TimeTravelZF.CertificateProperty

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.FamilyCode
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}
open Layout (scheme slotsFor)
variable {k : Nat} {u : Nat → Term 2} {w a b c : Term 2} {Γ : List (Formula 2)}

/-! Separate the parts of the 29-slot formula that depend on the
source sentence. Both tests on the log depend on the gate. -/
def left : Formula n → Formula n
  | .conj A _ => A
  | _ => .falsum
def right : Formula n → Formula n
  | .conj _ B => B
  | _ => .falsum

def fixed (k : Nat) := scheme k ⟨.atom (.eq .zero .zero), []⟩ (.zero 3) (.zero 1)
def ready (k : Nat) := left (left (fixed k))
def grade (k : Nat) := left (right (left (fixed k)))
def moving (k : Nat) := right (right (right (right (left (fixed k)))))
def physical (k : Nat) := left (left (right (fixed k)))
def pages (k : Nat) := right (right (left (right (fixed k))))
def checks (k : Nat) := right (right (fixed k))

def journal (k : Nat) (M : Model) (scanner : Program 3) :=
  left (right (left (right (scheme k M scanner (.zero 1)))))

def assemble (k : Nat) (A B C : Formula 29) :=
  Formula.conj
    (.conj (ready k) (.conj (grade k) (.conj A (.conj B (moving k)))))
    (.conj (.conj (physical k) (.conj C (pages k))) (checks k))

theorem splitScheme (k : Nat) (M : Model) (scanner : Program 3) (test : Program 1) :
    scheme k M scanner test = assemble k (intact test M.sentence (.var 10))
      (solvent test (.var 10)) (journal k M scanner) := rfl

def join (k : Nat) (u : Nat → Term 2) (a b c : Term 2) :=
  let f := Pattern.form (slotsFor k u)
  cons (.numeral 5) (Assembly.conj
    (Assembly.conj (f (ready k)) (Assembly.conj (f (grade k))
      (Assembly.conj a (Assembly.conj b (f (moving k))))))
    (Assembly.conj (Assembly.conj (f (physical k)) (Assembly.conj c (f (pages k))))
      (f (checks k))))

def inner (w : Term 2) := Term.unary .succ (.unary .succ w)
def joinOk (k : Nat) (ok : ∀ d, Proof Γ (expression (Pattern.width w d) (u d)))
    (ha : Proof Γ (well (inner w) a)) (hb : Proof Γ (well (inner w) b))
    (hc : Proof Γ (well (inner w) c)) :
    Proof Γ (well (.unary .succ w) (join k u a b c)) := by
  let f := Pattern.formProof (Layout.slotsOk k ok)
  exact exOk (andOk
    (andOk (f (ready k)) (andOk (f (grade k)) (andOk ha (andOk hb (f (moving k))))))
    (andOk (andOk (f (physical k)) (andOk hc (f (pages k)))) (f (checks k))))

theorem joinEq (k : Nat) (u : Nat → Term 2) (A B C : Formula 29) :
    join k u (Pattern.form (slotsFor k u) A) (Pattern.form (slotsFor k u) B)
      (Pattern.form (slotsFor k u) C) = Layout.propertyCode k u (assemble k A B C) := rfl

end TimeTravelZF.Arithmetic.Certificate.FamilyCode