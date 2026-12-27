module

public import Examples

/-! Underlying stationary-law results and axiom dependencies. See VerifyWaitingTime.lean for the v3 theorems. -/

#check MGkQueue.stationary_law
#print axioms MGkQueue.stationary_law

#check MGkQueue.schedule_valid
#print axioms MGkQueue.schedule_valid

#check MGkQueue.counts
#print axioms MGkQueue.counts

#check MGkQueue.Data.kernel_eq
#print axioms MGkQueue.Data.kernel_eq

#check MGkQueue.Certificate
#print axioms MGkQueue.Certificate

#check MGkQueue.Model.certificate
#print axioms MGkQueue.Model.certificate

#check MGkQueue.Model.tight
#print axioms MGkQueue.Model.tight

#check MGkQueue.Model.busy_limit
#print axioms MGkQueue.Model.busy_limit

#check MGkQueue.Model.deficit
#print axioms MGkQueue.Model.deficit

#check MGkQueue.Model.first_moment
#print axioms MGkQueue.Model.first_moment

#check MGkQueue.Data.mean_wait
#print axioms MGkQueue.Data.mean_wait

#check MGkQueue.response_bound
#print axioms MGkQueue.response_bound

#check MGkQueue.Model.time_occupation
#print axioms MGkQueue.Model.time_occupation

#check MGkQueue.Data.mean_response
#print axioms MGkQueue.Data.mean_response

#check MGkQueue.Data.little
#print axioms MGkQueue.Data.little

#check MGkQueue.Examples.one_server
#print axioms MGkQueue.Examples.one_server

#check MGkQueue.Examples.md1_wait
#print axioms MGkQueue.Examples.md1_wait

#check MGkQueue.Examples.md2
#print axioms MGkQueue.Examples.md2

#check MGkQueue.Examples.md2_weight
#print axioms MGkQueue.Examples.md2_weight

#check MGkQueue.Model.event_bound
#print axioms MGkQueue.Model.event_bound
