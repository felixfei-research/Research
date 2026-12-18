import SylvesterOrderBase
import SylvesterBatch02
namespace Sylvester
set_option maxRecDepth 12000
theorem order02 : certified 17834 21936 batch02 := by
  constructor <;> decide +kernel
theorem len02 : batch02.length = 512 := by decide +kernel
end Sylvester
