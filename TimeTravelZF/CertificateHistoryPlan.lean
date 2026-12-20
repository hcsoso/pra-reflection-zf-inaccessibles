import TimeTravelZF.CertificateMaximum

/-! The numerical analogue of the final maximal-history argument.
The seed and escape deductions may themselves use history induction. -/
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction

def assumptions (k : Nat) := cons (Assembly.neg conclusion) (context k)
def surrounding (k : Nat) : Proof hypotheses (envOk width (assumptions k)) :=
  extendEnv (negOk checkedConclusion) (checkedContext k)

structure HistoryPlan (k : Nat) where
  budget : Term 2
  property : Term 2
  seed : Term 2
  escape : Term 2

namespace HistoryPlan
variable {k : Nat} (h : HistoryPlan k)

def argument := Maximal.refuteCode (language k) width (assumptions k)
  h.budget h.property h.seed h.escape
def binaryProgram := generate (body k h.argument)
def generator := atArity h.binaryProgram

def Price := Proof hypotheses (expression width h.budget)
def FamilyOk := Proof hypotheses (well (.unary .succ width) h.property)
def First := Proof hypotheses ((rules (language k)).ok h.seed width (assumptions k)
    (Maximal.start (language k) h.budget h.property))
def Last := Proof hypotheses ((rules (language k)).ok h.escape width (assumptions k)
    (Assembly.neg (Maximal.maximal (language k) h.budget h.property)))

def refute (u : h.Price) (v : h.FamilyOk) (s : h.First) (e : h.Last) : refutation k h.argument :=
  Maximal.refute (w := width) (g := assumptions k) (b := h.budget) (a := h.property) (p := h.seed) (q := h.escape) (language k) (surrounding k) u v s e

def arbitraryArity (u : h.Price) (v : h.FamilyOk) (s : h.First) (e : h.Last) :
    Proof [] (law (Checked.checker k) (Target.statement k) h.binaryProgram) :=
  parameterProof k (body k h.argument) (compileRefutation k h.argument (h.refute u v s e))

def canonical (u : h.Price) (v : h.FamilyOk) (s : h.First) (e : h.Last) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k)) h.generator) :=
  canonicalProof k (body k h.argument) (compileRefutation k h.argument (h.refute u v s e))

end HistoryPlan
end TimeTravelZF.Arithmetic.Certificate.Uniform